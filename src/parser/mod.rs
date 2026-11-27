//! A parser for the SMT-LIB and Alethe formats.

mod datatypes;
mod error;
mod lexer;
mod operators;
mod rare;
pub(crate) mod tests;

use crate::{
    CarcaraResult, Error, Input,
    ast::{
        AnchorArg, Binder, BindingList, Operator, ParamOperator, Problem, ProblemPrelude, Proof,
        ProofCommand, ProofStep, QualifiedOperator, Rc, Sort, SortSubstitution, Subproof,
        Substitution, Term, build_sort, build_term,
        pool::Pool,
        rare_rules::{RareStatements, Rules},
    },
    utils::{HashCache, HashMapStack},
};
use carcara_macros::GenerateSetters;
use error::{BV_WIDTH_RANGE, assert_indexed_op_args_value, assert_num_args};
use indexmap::{IndexMap, IndexSet};
use rapidhash::{HashMapExt, RapidHashMap, RapidHashSet};
use rug::Integer;
use std::{io::Read, iter::Iterator, path::Path, str::FromStr};

pub use error::{ParserError, SortError};
pub use lexer::{Position, Reserved, Token};

/// A code source for [`Parser`], with a name and contents.
#[derive(Debug, Clone, Copy)]
pub struct Source<'s> {
    pub name: &'s Path,
    pub contents: &'s str,
}

impl<'s> Source<'s> {
    /// Constructs a new `Source` with the given `name` and `contents`.
    pub fn new(name: &'s Path, contents: &'s str) -> Self {
        Self { name, contents }
    }

    /// Constructs a new `Source` by reading the contents of a file.
    pub fn file(path: &'s Path, buf: &'s mut String) -> CarcaraResult<Self> {
        std::fs::File::open(path)
            .and_then(|mut f| f.read_to_string(buf))
            .map_err(|e| Error::Io { inner: e, file: path.into() })?;
        Ok(Self::new(path, buf))
    }

    /// Constructs a new `Source` by reading the contents of stdin.
    pub fn stdin(buf: &'s mut String) -> CarcaraResult<Self> {
        std::io::stdin()
            .read_to_string(buf)
            .map_err(|e| Error::Io { inner: e, file: "<stdin>".into() })?;
        Ok(Self::new(Path::new("<stdin>"), buf))
    }

    /// Constructs a new `Source` by reading the contents of a file, or from stdin if `path` is "-".
    pub fn file_or_stdin(path: &'s Path, buf: &'s mut String) -> CarcaraResult<Self> {
        if path == "-" {
            Self::stdin(buf)
        } else {
            Self::file(path, buf)
        }
    }
}

impl<'s> From<&'s str> for Source<'s> {
    fn from(value: &'s str) -> Self {
        Self::new(Path::new("<str>"), value)
    }
}

/// Configuration for [`Parser`].
#[derive(Debug, Clone, Copy, Default, GenerateSetters)]
#[const_setters]
pub struct Config {
    /// If `true`, the parser will automatically expand function definitions introduced by
    /// `define-fun` commands in the SMT problem. If `false`, those `define-fun`s are instead
    /// interpreted as a function declaration and an `assert` command that defines the function
    /// as equal to its body (or to a lambda term, if it contains arguments). Note that function
    /// definitions in the proof are always expanded.
    apply_function_defs: bool,

    /// If `true`, the parser will eliminate `let` bindings from terms during parsing. This is done
    /// by replacing any occurrence of a variable bound in the `let` binding with its corresponding
    /// value.
    expand_lets: bool,

    /// If `true`, this relaxes the type checking rules in Carcara to allow `Int`-`Real` subtyping.
    /// That is, terms of sort `Int` will be allowed in arithmetic operations where a `Real` term
    /// was expected. Note that this only applies to predefined operators --- passing an `Int` term
    /// to a function that expects a `Real` will still be an error.
    allow_int_real_subtyping: bool,

    /// Enables "strict" parsing. If `true`:
    /// - Unary `and`, `or` and `xor` terms are not allowed
    /// - Anchor arguments using the old syntax (i.e., `(:= <symbol> <term>)`) are not allowed
    strict: bool,

    /// If `true`, the parser will parse arguments to the `hole` rule, expecting them to be valid
    /// terms. If `false`, the arguments are skipped without being parsed, except for a first
    /// argument that is a string literal, which is kept as the only argument of the step.
    parse_hole_args: bool,

    /// If `true`, allow indexed operators (usually used like so: `((_ <op> <op_args>...)
    /// <args>...)`) to be used in "higher-order" fashion, that is, by omitting the `_` construction
    /// and passing the operator arguments and regular arguments together: `(<op> <op_args>...
    /// <args>...)`.
    allow_higher_order_indexed_ops: bool,

    /// If `true`, allow local sort parameters declared with a leading `@` character (e.g. `@T`) to
    /// also be referenced with the `@` omitted (i.e., both `T` or `@T` are accepted).
    ///
    /// This behaviour is seen in some legacy rare files.
    implicit_at_sort_alias: bool,

    /// If `true`, allow old (SMT-LIB versions < 2.6) syntax for datatype testers, namely `is-cons`
    /// instead of `(_ is cons)`.
    allow_legacy_tester_syntax: bool,

    /// If `true`, allow bitvector sorts and terms whose width is not statically known, like
    /// `(_ BitVec n)`. These are only needed when parsing Rare rules, and are represented with the
    /// `ParamBitVec` sort.
    allow_parametric_bitvec_widths: bool,
}

impl Config {
    /// Constructs a new `Config`, with default settings.
    pub const fn new() -> Self {
        // I can't just call `default()` because it is not const :/
        Self {
            apply_function_defs: false,
            expand_lets: false,
            allow_int_real_subtyping: false,
            strict: false,
            parse_hole_args: false,
            allow_higher_order_indexed_ops: false,
            implicit_at_sort_alias: false,
            allow_legacy_tester_syntax: false,
            allow_parametric_bitvec_widths: false,
        }
    }
}

/// Parses an SMT problem instance (in the SMT-LIB format) and its associated proof (in the Alethe
/// format). If the instance includes a set of Rare rewrite rules, also parses them.
///
/// This returns the parsed problem, proof, and rules, as well as the `Pool` used in parsing.
pub fn parse<'s>(input: Input<'s>, config: Config) -> CarcaraResult<(Problem, Proof, Rules, Pool)> {
    let mut pool = Pool::new();
    parse_with_pool(input, config, &mut pool)
        .map(|(prelude, proof, rules)| (prelude, proof, rules, pool))
}

/// Given an existing [`Pool`], parses an SMT problem instance (in the SMT-LIB format) and its
/// associated proof (in the Alethe format). If the instance includes a set of Rare rewrite rules,
/// also parses them.
///
/// This returns the parsed problem, proof, and rules.
pub fn parse_with_pool<'s>(
    input: Input<'s>,
    config: Config,
    pool: &mut Pool,
) -> CarcaraResult<(Problem, Proof, Rules)> {
    // Reserve space in the pool upfront, to avoid rehashing it repeatedly while parsing. In our
    // benchmarks, each new term corresponds to roughly 80 bytes of input, so this overestimates the
    // number of terms a bit
    pool.reserve((input.problem.contents.len() + input.proof.contents.len()) / 64);
    let mut parser = Parser::new(pool, config, input.problem)?;
    let problem = parser.parse_problem()?;
    parser.reset(input.proof)?;
    let proof = parser.parse_proof()?;
    if let Some(rules) = input.rare_rules {
        // The rules are parsed with a new parser, so that the symbols declared or defined in the
        // problem and proof are not in scope
        let config = config
            .allow_higher_order_indexed_ops(true)
            .allow_parametric_bitvec_widths(true);
        let rules = Parser::new(pool, config, rules)?.parse_rare()?;
        return Ok((problem, proof, rules));
    }
    Ok((problem, proof, RareStatements { rules: IndexMap::new() }))
}

/// A function definition, from a `define-fun` command.
struct FunctionDef<'s> {
    params: Vec<(&'s str, Rc<Sort>)>,
    body: Rc<Term>,
}

impl<'s> FunctionDef<'s> {
    fn apply(&self, p: &mut Pool, args: Vec<Rc<Term>>) -> Result<Rc<Term>, ParserError> {
        assert_num_args(&args, self.params.len())?;
        if args.is_empty() {
            return Ok(self.body.clone());
        }

        for (arg, (_, expected)) in args.iter().zip(self.params.iter()) {
            let got = p.sort(arg);

            if !expected.is_compatible(got.as_ref()) {
                return Err(SortError {
                    expected: vec![expected.clone()].into_boxed_slice(),
                    got,
                }
                .into());
            }
        }

        // Build a hash map of all the parameter names and the values they will
        // take
        let substitution = self
            .params
            .iter()
            .zip(args)
            .map(|((n, s), arg)| (p.add(Term::new_var(*n, s.clone())), arg))
            .collect();

        // Since we already checked the sorts of the arguments, creating this substitution
        // can never fail
        let result = Substitution::new(p, substitution)
            .unwrap()
            .apply(p, &self.body);
        Ok(result)
    }
}

/// A sort definition, from a `define-sort` command.
#[derive(Debug)]
struct SortDef {
    params: Vec<String>,
    body: Rc<Sort>,
}

/// The state of the parser.
///
/// This holds all the function, constant or sort declarations and definitions, as well as the term
/// pool used by the parser.
#[derive(Default)]
struct ParserState<'s> {
    symbol_table: HashMapStack<HashCache<&'s str>, (Rc<Sort>, Rc<Term>)>,
    function_defs: RapidHashMap<&'s str, FunctionDef<'s>>,

    /// Maps each declared sort to its arity. If the arity is 0, also stores a cached copy of the
    /// constructed `Sort::Atom`.
    sort_declarations: RapidHashMap<&'s str, (usize, Option<Rc<Sort>>)>,
    datatype_declarations: HashMapStack<&'s str, usize>,
    sort_defs: RapidHashMap<&'s str, SortDef>,

    /// A scoped map from command ids to their position. This only includes ids from open subproofs.
    step_ids: HashMapStack<HashCache<&'s str>, usize>,

    /// A global set of all command ids, to make sure they are not repeated.
    all_ids: RapidHashSet<&'s str>,

    /// Maps each datatype constructor `<cons>` to the sort of its legacy tester `is-<cons>`. Only
    /// populated if `allow_legacy_tester_syntax` is enabled.
    legacy_testers: RapidHashMap<&'s str, Rc<Sort>>,
}

/// A parser for the Alethe proof format.
pub struct Parser<'p, 's> {
    pool: &'p mut Pool,
    config: Config,
    lexer: lexer::Lexer<'s>,
    current_token: Token<'s>,
    current_position: usize,
    state: ParserState<'s>,
    is_real_only_logic: bool,
    problem: Option<Problem>,
}

impl<'p, 's> Parser<'p, 's> {
    /// Constructs a new `Parser` from a [`Source`].
    ///
    /// This operation can fail if there is an IO or lexer error on the first token.
    pub fn new(pool: &'p mut Pool, config: Config, input: Source<'s>) -> CarcaraResult<Self> {
        let mut lexer = lexer::Lexer::new(input);
        let (current_token, current_position) = lexer.next_token()?;
        Ok(Parser {
            pool,
            config,
            lexer,
            current_token,
            current_position,
            state: ParserState::default(),
            is_real_only_logic: false,
            problem: None,
        })
    }

    /// Resets the parser position and sets its input to `input`. This keeps the parser state,
    /// including all function, constant and sort declarations.
    pub fn reset(&mut self, input: Source<'s>) -> CarcaraResult<()> {
        let mut lexer = lexer::Lexer::new(input);
        let (current_token, current_position) = lexer.next_token()?;
        self.lexer = lexer;
        self.current_token = current_token;
        self.current_position = current_position;
        Ok(())
    }

    /// Returns the name of the current input source.
    fn source_name(&self) -> &Path {
        self.lexer.source.name
    }

    /// Wraps a `ParserError` into a crate level error, by adding the given position and the current
    /// source name.
    fn err(&self, inner: impl Into<ParserError>, pos: usize) -> Error {
        Error::Parser(
            inner.into(),
            self.lexer.offset_to_position(pos),
            self.source_name().into(),
        )
    }

    /// Advances the parser one token, and returns the previous `current_token`.
    fn next_token(&mut self) -> CarcaraResult<(Token<'s>, usize)> {
        use std::mem::replace;

        let (new_token, new_position) = self.lexer.next_token()?;
        let old_token = replace(&mut self.current_token, new_token);
        let old_position = replace(&mut self.current_position, new_position);
        Ok((old_token, old_position))
    }

    /// Inserts a new symbol into the parser symbol table, with the provided sort, and returns the
    /// constructed variable term.
    fn declare_symbol(&mut self, symbol: &'s str, sort: Rc<Sort>) -> Rc<Term> {
        let var = self.pool.add(Term::Var(symbol.to_owned(), sort.clone()));
        self.state
            .symbol_table
            .insert(HashCache::new(symbol), (sort, var.clone()));
        var
    }

    /// Searches the symbol table for a symbol, and, if found, returns its sort.
    fn get_symbol<'a>(&'a self, symbol: &'a str) -> Option<&'a Rc<Sort>> {
        let cached = HashCache::new(symbol);
        self.state.symbol_table.get(&cached).map(|(sort, _)| sort)
    }

    /// Returns `true` if the symbol table has a symbol with that name, and its sort is
    /// `Sort::Type`.
    fn has_sort_symbol(&mut self, symbol: &str) -> bool {
        self.get_symbol(symbol)
            .is_some_and(|sort| *sort.as_ref() == Sort::Type)
    }

    /// Returns a sort error if `got` does not equal `expected`.
    fn check_sort_eq(&mut self, expected: &Sort, got: &Rc<Sort>) -> Result<(), SortError> {
        if expected.is_compatible(got) {
            Ok(())
        } else {
            let expected = self.pool.add_sort(expected.clone());
            Err(SortError {
                expected: vec![expected].into_boxed_slice(),
                got: got.clone(),
            })
        }
    }

    /// Returns a sort error if `got` is not one of `possibilities`.
    fn check_sort_one_of(
        &mut self,
        possibilities: &[Sort],
        got: &Rc<Sort>,
    ) -> Result<(), SortError> {
        if possibilities.iter().any(|p| p.is_compatible(got)) {
            Ok(())
        } else {
            let expected: Vec<_> = possibilities
                .iter()
                .map(|s| self.pool.add_sort(s.clone()))
                .collect();

            Err(SortError {
                expected: expected.into_boxed_slice(),
                got: got.clone(),
            })
        }
    }

    /// Makes sure all sorts in `sequence` are one of `possibilities`.
    fn check_sort_all(
        &mut self,
        possibilities: &[Sort],
        sequence: &[Rc<Sort>],
    ) -> Result<(), SortError> {
        for s in sequence {
            self.check_sort_one_of(possibilities, s)?;
        }
        Ok(())
    }

    /// Makes sure `got` is a valid `Array` sort, with the given key and value sorts.
    fn check_array_sort(
        &mut self,
        key: Option<&Rc<Sort>>,
        value: Option<&Rc<Sort>>,
        got: &Rc<Sort>,
    ) -> Result<(), SortError> {
        let any = build_sort!(self.pool, (Atom "?"));

        let expected = {
            let [key, value] = [key, value].map(|s| s.cloned().unwrap_or_else(|| any.clone()));
            vec![self.pool.add_sort(Sort::Array(key, value))].into_boxed_slice()
        };
        let Sort::Array(got_key, got_value) = got.as_ref() else {
            return Err(SortError { expected, got: got.clone() });
        };
        if key.is_some_and(|k| !got_key.is_compatible(k))
            || value.is_some_and(|v| !got_value.is_compatible(v))
        {
            return Err(SortError { expected, got: got.clone() });
        }
        Ok(())
    }

    /// Shortcut for `self.problem.as_mut().unwrap().prelude`
    fn prelude(&mut self) -> &mut ProblemPrelude {
        &mut self.problem.as_mut().unwrap().prelude
    }

    /// Shortcut for `self.problem.as_mut().unwrap().premises`
    fn premises(&mut self) -> &mut IndexSet<Rc<Term>> {
        &mut self.problem.as_mut().unwrap().premises
    }

    /// Constructs and sort checks a variable term.
    fn make_var(&mut self, iden: &'s str) -> Result<Rc<Term>, ParserError> {
        let cached = HashCache::new(iden);
        let sort = match self.state.symbol_table.get(&cached) {
            Some((_, var)) => return Ok(var.clone()),
            None => {
                // If legacy tester syntax is enabled, `is-<cons>` might be the tester for `<cons>`
                let tester = iden
                    .strip_prefix("is-")
                    .and_then(|cons| self.state.legacy_testers.get(cons));
                match tester {
                    Some(s) => s.clone(),
                    None => return Err(ParserError::UndefinedIden(cached.unwrap().to_owned())),
                }
            }
        };
        Ok(self.pool.add(Term::Var(cached.unwrap().to_owned(), sort)))
    }

    /// Return whether we should interpret integer constants as `Real`s.
    ///
    /// If we are working with a logic that contains reals but does not contain integers, and if we
    /// are parsing the problem and not the proof, this will be true.
    fn interpret_ints_as_reals(&self) -> bool {
        self.is_real_only_logic && self.problem.is_some()
    }

    /// Constructs and sort checks an application term.
    fn make_app(
        &mut self,
        function: Rc<Term>,
        args: Vec<Rc<Term>>,
    ) -> Result<Rc<Term>, ParserError> {
        let sort = self.pool.sort(&function);
        let (params, sorts) = {
            if let Sort::Function(sorts) = sort.as_ref() {
                (None, sorts)
            } else if let Sort::Par(vars, p_sort) = sort.as_ref() {
                if let Sort::Function(sorts) = p_sort.as_ref() {
                    (Some(vars), sorts)
                } else {
                    // Parametric function does not have function sort
                    return Err(ParserError::NotAFunction(p_sort.clone()));
                }
            } else {
                // Function does not have function sort
                return Err(ParserError::NotAFunction(sort.clone()));
            }
        };
        // We allow partial application
        assert_num_args(&args, 1..sorts.len())?;
        let mut map = RapidHashMap::new();
        for i in 0..args.len() {
            let arg_sort_i = self.pool.sort(&args[i]);
            if let Some(params) = params {
                if !sorts[i].match_with(params, &arg_sort_i, &mut map) {
                    return Err(ParserError::IncompatibleSorts(
                        sorts[i].clone(),
                        arg_sort_i.clone(),
                    ));
                }
                continue;
            };
            self.check_sort_eq(&sorts[i], &arg_sort_i)?;
        }
        Ok(self.pool.add(Term::App(function, args)))
    }

    /// Consumes the current token if it equals `expected`. Returns an error otherwise.
    fn expect_token(&mut self, expected: Token) -> CarcaraResult<()> {
        let (got, pos) = self.next_token()?;
        if got == expected {
            Ok(())
        } else {
            Err(self.err(ParserError::UnexpectedToken(got.to_string()), pos))
        }
    }

    /// Consumes the current token if it is a symbol, and returns the inner `&str`. Returns an error
    /// otherwise.
    fn expect_symbol(&mut self) -> CarcaraResult<&'s str> {
        match self.next_token()? {
            (Token::Symbol(s), _) => Ok(s),
            (other, pos) => Err(self.err(ParserError::UnexpectedToken(other.to_string()), pos)),
        }
    }

    /// Returns `true` if the current token is the keyword `keyword`.
    fn is_keyword(&self, keyword: &str) -> bool {
        matches!(&self.current_token, Token::Keyword(k) if *k == keyword)
    }

    /// Consumes the current token if it is the keyword `keyword`. Returns an error otherwise.
    fn expect_keyword(&mut self, keyword: &str) -> CarcaraResult<()> {
        match self.next_token()? {
            (Token::Keyword(k), _) if k == keyword => Ok(()),
            (other, pos) => Err(self.err(ParserError::UnexpectedToken(other.to_string()), pos)),
        }
    }

    /// Consumes the current token if it is any keyword, and returns the inner `&str`. Returns an
    /// error otherwise.
    fn expect_any_keyword(&mut self) -> CarcaraResult<&'s str> {
        match self.next_token()? {
            (Token::Keyword(s), _) => Ok(s),
            (other, pos) => Err(self.err(ParserError::UnexpectedToken(other.to_string()), pos)),
        }
    }

    /// Like [`Parser::expect_symbol`], but also enforces that the symbol is not a built-in sort
    /// name.
    fn expect_new_sort_name(&mut self) -> CarcaraResult<&'s str> {
        #[rustfmt::skip] // So the list is not broken into many lines
        let builtin_sorts = [
            "->", "Bool", "Int", "Real", "String", "RegLan", "Type", "Array", "rare-list",
            "RareList", "Set", "Tuple", "UnitTuple", "Relation", "BitVec",
        ];
        let pos = self.current_position;
        let name = self.expect_symbol()?;
        if builtin_sorts.contains(&name) {
            return Err(self.err(ParserError::RedeclaredBuiltinSort(name.to_owned()), pos));
        }
        Ok(name)
    }

    /// Consumes the current token if it is a numeral, and returns the inner `Integer`. Returns an
    /// error otherwise.
    fn expect_numeral(&mut self) -> CarcaraResult<Integer> {
        match self.next_token()? {
            (Token::Numeral(n), _) => Ok(n),
            (other, pos) => Err(self.err(ParserError::UnexpectedToken(other.to_string()), pos)),
        }
    }

    /// Calls `parse_func` repeatedly until a closing parenthesis is reached.
    ///
    /// If `non_empty` is true, empty sequences will result in an error. This method consumes the
    /// ending `)` token.
    fn parse_sequence<T, F>(&mut self, mut parse_func: F, non_empty: bool) -> CarcaraResult<Vec<T>>
    where
        F: FnMut(&mut Self) -> CarcaraResult<T>,
    {
        let mut result = Vec::new();
        while self.current_token != Token::CloseParen {
            result.push(parse_func(self)?);
        }
        if non_empty && result.is_empty() {
            Err(self.err(ParserError::EmptySequence, self.current_position))
        } else {
            self.next_token()?; // Consume `)` token
            Ok(result)
        }
    }

    /// Consumes and drops tokens until the matching closing parenthesis is reached.
    fn ignore_until_close_parens(&mut self) -> CarcaraResult<()> {
        let mut parens_depth = 1;
        while parens_depth > 0 {
            let token = self.next_token()?;
            parens_depth += match token {
                (Token::OpenParen, _) => 1,
                (Token::CloseParen, _) => -1,
                (Token::Eof, pos) => {
                    return Err(self.err(ParserError::UnexpectedToken(Token::Eof.to_string()), pos));
                }
                _ => 0,
            };
        }
        Ok(())
    }

    /// Consumes and ignores attributes and their values until a closing parenthesis is reached.
    fn ignore_remaining_attributes(&mut self) -> CarcaraResult<()> {
        while let Token::Keyword(_) = self.current_token {
            self.next_token()?;
            match self.current_token {
                // If we reached the closing parenthesis or the end of the file, we stop
                Token::CloseParen | Token::Eof => break,

                // If there is no value for this attribute, we may encounter the next attribute, in
                // which case we must continue without consuming the keyword token
                Token::Keyword(_) => (),

                // If there is a single token as a value we consume it
                Token::Symbol(_)
                | Token::Numeral(_)
                | Token::Decimal(_)
                | Token::Bitvector(_, _)
                | Token::String(_)
                | Token::ReservedWord(_) => {
                    self.next_token()?;
                }

                // And if the value is an s-expression we read tokens until it's closed
                Token::OpenParen => {
                    self.next_token()?;
                    self.ignore_until_close_parens()?;
                }
            }
            if self.current_token == Token::CloseParen {
                break;
            }
        }
        Ok(())
    }

    /// Reads an SMT-LIB script and parses the assertions, declarations and definitions.
    ///
    /// The following commands are parsed:
    ///
    /// - `assert`
    /// - `declare-const`
    /// - `declare-fun`
    /// - `declare-sort`
    /// - `define-fun`
    /// - `set-logic`
    ///
    /// All other commands are ignored. This method returns a hash set containing the premises
    /// introduced in `assert` commands.
    pub fn parse_problem(&mut self) -> CarcaraResult<Problem> {
        self.problem = Some(Problem::new());

        while self.current_token != Token::Eof {
            self.expect_token(Token::OpenParen)?;
            let (token, pos) = self.next_token()?;
            match token {
                Token::ReservedWord(Reserved::DeclareFun) => {
                    let (name, sort) = self.parse_declare_fun()?;
                    self.declare_symbol(name, sort.clone());
                    self.prelude()
                        .function_declarations
                        .push((name.to_owned(), sort));
                }
                Token::ReservedWord(Reserved::DeclareConst) => {
                    let name = self.expect_symbol()?;
                    let sort = self.parse_sort()?;
                    self.expect_token(Token::CloseParen)?;
                    self.declare_symbol(name, sort.clone());
                    self.prelude()
                        .function_declarations
                        .push((name.to_owned(), sort));
                }
                Token::ReservedWord(Reserved::DeclareSort) => {
                    let (name, arity) = self.parse_declare_sort()?;

                    self.prelude()
                        .sort_declarations
                        .push((name.to_owned(), arity));

                    // For 0-arity sorts, we store a cached version of the constructed `Sort`, to
                    // avoid constructing it and calling the pool on every reference.
                    let cached = if arity == 0 {
                        Some(self.pool.add_sort(Sort::Atom(name.into(), [].into())))
                    } else {
                        None
                    };
                    self.state.sort_declarations.insert(name, (arity, cached));
                }
                Token::ReservedWord(Reserved::DeclareDatatype) => self.parse_declare_datatype()?,
                Token::ReservedWord(Reserved::DeclareDatatypes) => {
                    self.parse_declare_datatypes()?;
                }
                Token::ReservedWord(Reserved::DefineFun) => {
                    let (name, func_def) = self.parse_define_fun()?;

                    if self.config.apply_function_defs {
                        self.state.function_defs.insert(name, func_def);
                    } else {
                        // If `self.apply_function_defs` is false, we instead add the function name
                        // to the symbol table, and add a new premise that defines the function
                        let lambda_term = if func_def.params.is_empty() {
                            func_def.body
                        } else {
                            let params = func_def
                                .params
                                .into_iter()
                                .map(|(name, sort)| (name.to_owned(), sort))
                                .collect();
                            self.pool.add(Term::Binder(
                                Binder::Lambda,
                                BindingList(params),
                                func_def.body,
                            ))
                        };
                        let sort = self.pool.sort(&lambda_term);
                        let var_term = self.declare_symbol(name, sort.clone());
                        let assertion_term = self
                            .pool
                            .add(Term::Op(Operator::Equals, vec![var_term, lambda_term]));
                        self.premises().insert(assertion_term);
                    }
                }
                Token::ReservedWord(Reserved::DefineFunRec) => self.parse_define_fun_rec(false)?,
                Token::ReservedWord(Reserved::DefineFunsRec) => self.parse_define_fun_rec(true)?,
                Token::ReservedWord(Reserved::DefineSort) => {
                    let (name, def) = self.parse_define_sort()?;
                    self.state.sort_defs.insert(name, def);
                }
                Token::ReservedWord(Reserved::Assert) => {
                    let term = self.parse_term()?;
                    self.expect_token(Token::CloseParen)?;
                    self.premises().insert(term);
                }
                Token::ReservedWord(Reserved::CheckSatAssuming) => {
                    self.expect_token(Token::OpenParen)?;
                    let terms = self.parse_sequence(Self::parse_term, true)?;
                    self.expect_token(Token::CloseParen)?;
                    self.premises().extend(terms);
                }
                Token::ReservedWord(Reserved::SetLogic) => {
                    let logic = self.expect_symbol()?;
                    self.expect_token(Token::CloseParen)?;
                    self.prelude().logic = Some(logic.to_owned());

                    // When the problem's logic contains real numbers but not integers, integer
                    // literals should be parsed as reals. For instance, `1` should be interpreted
                    // as `1.0`. We must be careful to avoid false positives with non-standard
                    // logics like "HORN".
                    self.is_real_only_logic =
                        (logic.contains("LRA") || logic.contains("NRA") || logic.contains("RDL"))
                            && !logic.contains('I');
                }
                // Some commands cannot be safely ignored, so we reject them explicitly
                Token::Symbol(s) if matches!(s, "push" | "pop" | "reset" | "reset-assertions") => {
                    return Err(self.err(ParserError::UnsupportedCommand(s.to_owned()), pos));
                }
                _ => {
                    // If the command is not one of the commands we care about, we just ignore it.
                    // We do that by reading tokens until the command parenthesis is closed
                    self.ignore_until_close_parens()?;
                }
            }
        }
        Ok(self.problem.take().unwrap())
    }

    /// Parses a proof in the Alethe format. All function, constant and sort declarations needed
    /// should already be in the parser state. Note that the `premises` field in the proof will not
    /// be set.
    pub fn parse_proof(&mut self) -> CarcaraResult<Proof> {
        // To avoid stack overflows in proofs with many nested subproofs, we parse the subproofs
        // iteratively, instead of recursively. Therefore, we need to manually keep a stack.
        //
        // Each frame of the stack stores the subproof that is being constructed, the id of the
        // step that will end it, and a bool representing whether a `step` has been issued yet.
        // The first frame of the stack represents the root proof, so every
        // field except for the subproof commands is irrelevant.
        let mut stack: Vec<(Subproof, &'s str, bool)> = vec![(Subproof::default(), "", false)];

        let mut next_subproof_context_id = 0;

        let mut constant_definitions = Vec::new();

        // Some proofs may include an extra set of surrounding parentheses around the whole proof
        let mut has_extra_surrounding_parens = false;
        let mut read_first_token = false;

        // Some solvers print the satisfiability result (unsat) together with the proof. To save the
        // user from having to remove this, we consume this first "unsat" token if it exists
        if self.current_token == Token::Symbol("unsat") {
            self.next_token()?;
        }

        while self.current_token != Token::Eof && self.current_token != Token::CloseParen {
            self.expect_token(Token::OpenParen)?;

            if !read_first_token && self.current_token == Token::OpenParen
                || self.current_token == Token::CloseParen
            {
                has_extra_surrounding_parens = true;
                read_first_token = true;
                continue;
            }
            read_first_token = true;

            let (token, position) = self.next_token()?;

            let (id, command) = match token {
                Token::ReservedWord(Reserved::Assume) => {
                    let (id, term) = self.parse_assume_command()?;

                    // Check whether the assume appears after a step.
                    if stack.last().unwrap().2 {
                        // It is permissible but weird if it happens at the top level.
                        if stack.len() == 1 {
                            log::warn!("`assume` command '{}' appears after `step` commands", &id);
                        }
                        // It is disallowed within subproofs.
                        else {
                            return Err(self.err(
                                ParserError::AssumeAfterStepInSubproof(id.to_owned()),
                                position,
                            ));
                        }
                    }

                    (id, ProofCommand::Assume { id: id.to_owned(), term })
                }
                Token::ReservedWord(Reserved::Step) => {
                    stack.last_mut().unwrap().2 = true;
                    let end_step_id = stack.last().map(|(_, id, _)| *id);
                    let (id, step) = self.parse_step_command(end_step_id)?;
                    (id, ProofCommand::Step(step))
                }
                Token::ReservedWord(Reserved::DefineFun) => {
                    let (name, func_def) = self.parse_define_fun()?;
                    if func_def.params.is_empty() {
                        let sort = self.pool.sort(&func_def.body);
                        constant_definitions.push((name.to_owned(), func_def.body.clone(), sort));
                    }
                    self.state.function_defs.insert(name, func_def);
                    continue;
                }
                Token::ReservedWord(Reserved::Anchor) => {
                    let (end_step_id, args) = self.parse_anchor_command()?;

                    // When we encounter an `anchor` command, we push a new scope into the step ids
                    // symbol table, a fresh commands vector into the commands stack for the
                    // subproof to fill, and the `anchor` data (end step and arguments) into their
                    // respective stacks. All of this will be popped off at the end of the subproof.
                    // We don't need to push a new scope into the symbol table because
                    // `Parser::parse_anchor_command` already does that for us
                    self.state.step_ids.push_scope();
                    let subproof = Subproof {
                        commands: Vec::new(),
                        args,
                        context_id: next_subproof_context_id,
                    };
                    stack.push((subproof, end_step_id, false));
                    next_subproof_context_id += 1;
                    continue;
                }
                _ => {
                    return Err(self.err(ParserError::UnexpectedToken(token.to_string()), position));
                }
            };
            if self.state.all_ids.contains(id) {
                return Err(self.err(ParserError::RepeatedStepId(id.to_owned()), position));
            }

            let (top_subproof, top_end_step, _) = stack.last_mut().unwrap();
            top_subproof.commands.push(command);
            if *top_end_step == id {
                // If this is the last step in a subproof, we need to pop all the subproof data off
                // of the stacks and build the subproof command with it
                self.state.symbol_table.pop_scope();
                self.state.step_ids.pop_scope();
                let (subproof, _, _) = stack.pop().unwrap();

                // The subproof must contain at least two commands: the end step and the previous
                // command it implicitly references
                if subproof.commands.len() < 2 {
                    return Err(self.err(ParserError::EmptySubproof(id.to_owned()), position));
                }

                // We also need to make sure that the last command is in fact a `step`
                if !subproof.commands.last().unwrap().is_step() {
                    return Err(self.err(
                        ParserError::LastSubproofStepIsNotStep(id.to_owned()),
                        position,
                    ));
                }

                let (outer, _, _) = stack.last_mut().unwrap();
                outer.commands.push(ProofCommand::Subproof(subproof));
            }
            let index = stack.last().unwrap().0.commands.len() - 1;
            self.state.all_ids.insert(id);
            self.state.step_ids.insert(HashCache::new(id), index);
        }

        if has_extra_surrounding_parens {
            self.expect_token(Token::CloseParen)?;
        }
        self.expect_token(Token::Eof)?;

        let commands = match stack.len() {
            0 => unreachable!(),
            1 => stack.pop().unwrap().0.commands,

            // If there is more than one layer in the stack, we are inside a subproof that should be
            // closed before the outer proof is finished
            _ => {
                return Err(self.err(
                    ParserError::UnclosedSubproof(stack.pop().unwrap().1.to_owned()),
                    self.current_position,
                ));
            }
        };
        Ok(Proof {
            constant_definitions,
            commands,
            filename: self.source_name().into(),
        })
    }

    /// Parses an `assume` proof command. This method assumes that the `(` and `assume` tokens were
    /// already consumed.
    fn parse_assume_command(&mut self) -> CarcaraResult<(&'s str, Rc<Term>)> {
        let id = self.expect_symbol()?;
        let term = self.parse_term_expecting_sort(&Sort::Bool)?;
        self.ignore_remaining_attributes()?;
        self.expect_token(Token::CloseParen)?;
        Ok((id, term))
    }

    /// Parses a `step` proof command. This method assumes that the `(` and `step` tokens were
    /// already consumed. If the step is inside a subproof, `end_step_id` must be the id of the
    /// step that ends that subproof.
    fn parse_step_command(
        &mut self,
        end_step_id: Option<&str>,
    ) -> CarcaraResult<(&'s str, ProofStep)> {
        let id = self.expect_symbol()?;
        let is_end_step = end_step_id == Some(id);
        let clause = self.parse_clause()?;
        self.expect_keyword("rule")?;
        let rule = match self.next_token()? {
            (Token::Symbol(s), _) => s.to_owned(),
            (Token::ReservedWord(r), _) => format!("{}", r),
            (other, pos) => {
                return Err(self.err(ParserError::UnexpectedToken(other.to_string()), pos));
            }
        };

        let premises = if self.is_keyword("premises") {
            self.next_token()?;
            self.expect_token(Token::OpenParen)?;
            self.parse_sequence(|p| p.parse_step_premise(is_end_step), true)?
        } else {
            Vec::new()
        };

        let args = if self.is_keyword("args") {
            self.next_token()?;
            self.expect_token(Token::OpenParen)?;

            // If the rule is `hole` and `--parse-hole-args` is not enabled, we want to allow any
            // invalid arguments, so we read the rest of the `:args` attribute without trying to
            // parse anything. The exception is a first argument that is a string literal: solvers
            // use it to say why the step is a hole (e.g. `"TRUST_THEORY_REWRITE"`), and a lone
            // token cannot fail to parse, so it is kept as the only argument of the step
            // TODO: parse hole args by default, following the spec
            if rule == "hole" && !self.config.parse_hole_args {
                let marker = match &self.current_token {
                    Token::String(marker) => Some(self.pool.add(Term::new_string(marker.clone()))),
                    _ => None,
                };
                self.ignore_until_close_parens()?;
                marker.into_iter().collect()
            } else {
                self.parse_sequence(Self::parse_term, true)?
            }
        } else {
            Vec::new()
        };

        // For some rules (notably the `subproof` rule), there is also a `:discharge` attribute that
        // takes a series of command ids, in addition to the regular premises
        // TODO: Don't parse the :discharge attribute, as it was never part of the spec. Instead
        // look at the subproof `assume`s and the clause terms directly.
        let discharge = if self.is_keyword("discharge") {
            self.next_token()?;
            self.expect_token(Token::OpenParen)?;
            self.parse_sequence(|p| p.parse_discharge_premise(id), true)?
        } else {
            Vec::new()
        };

        self.ignore_remaining_attributes()?;
        self.expect_token(Token::CloseParen)?;

        let step = ProofStep {
            id: id.to_owned(),
            clause,
            rule,
            premises,
            args,
            discharge,
        };
        Ok((id, step))
    }

    /// Parses a premise for a `step` command. This already converts it into the depth and command
    /// index used to reference commands in the AST. `is_end_step` must be `true` if the step ends
    /// a subproof.
    fn parse_step_premise(&mut self, is_end_step: bool) -> CarcaraResult<(usize, usize)> {
        let position = self.current_position;
        let id = HashCache::new(self.expect_symbol()?);
        let Some((depth, &index)) = self.state.step_ids.get_with_depth(&id) else {
            return Err(self.err(
                ParserError::UndefinedStepId(id.unwrap().to_owned()),
                position,
            ));
        };

        // The step that ends a subproof is in the outer scope, so it can't use the commands inside
        // the subproof as premises
        if is_end_step && depth == self.state.step_ids.height() - 1 {
            let error = ParserError::PremiseInsideClosedSubproof(id.unwrap().to_owned());
            return Err(self.err(error, position));
        }
        Ok((depth, index))
    }

    /// Parses an argument for the `:discharge` attribute.
    ///
    /// Due to a bug in veriT, commands local to the current subproof are passed by their "relative"
    /// id. That is, the command `t5.t4.h2` is passed as simply `h2`. This behavior is not present
    /// in other SMT solvers, like cvc5. To work around that, this function tries to find the
    /// command considering both possibilities.
    fn parse_discharge_premise(&mut self, root_id: &str) -> CarcaraResult<(usize, usize)> {
        let position = self.current_position;
        let id = self.expect_symbol()?;
        let absolute_id = format!("{}.{}", root_id, id);
        let id = HashCache::new(id);
        let absolute_id = HashCache::new(absolute_id.as_str());
        self.state
            .step_ids
            .get_with_depth(&absolute_id)
            .or_else(|| self.state.step_ids.get_with_depth(&id))
            .map(|(d, &i)| (d, i))
            .ok_or_else(|| {
                self.err(
                    ParserError::UndefinedStepId(id.unwrap().to_owned()),
                    position,
                )
            })
    }

    /// Parses an `anchor` proof command. This method assumes that the `(` and `anchor` tokens were
    /// already consumed.
    ///
    /// In order to parse the subproof arguments, this method pushes a new scope into the symbol
    /// table which must be removed after parsing the subproof.
    fn parse_anchor_command(&mut self) -> CarcaraResult<(&'s str, Vec<AnchorArg>)> {
        self.expect_keyword("step")?;
        let end_step_id = self.expect_symbol()?;

        // We have to push a new scope into the symbol table in order to parse the subproof
        // arguments
        self.state.symbol_table.push_scope();

        let args = if self.is_keyword("args") {
            self.next_token()?;
            self.expect_token(Token::OpenParen)?;
            self.parse_sequence(Parser::parse_anchor_argument, true)?
        } else {
            Vec::new()
        };
        self.ignore_remaining_attributes()?;
        self.expect_token(Token::CloseParen)?;
        Ok((end_step_id, args))
    }

    /// Parses an argument for an `anchor` proof command. This can be either a variable binding of
    /// the form `(<symbol> <sort>)` or an assignment, of the form `(:= (<symbol> <sort>) <term>)`.
    fn parse_anchor_argument(&mut self) -> CarcaraResult<AnchorArg> {
        self.expect_token(Token::OpenParen)?;
        Ok(if self.is_keyword("=") {
            self.next_token()?;

            // To make Carcara more robust to recent changes in the Alethe format, we support
            // parsing the two versions of assign-style anchor arguments:
            // - the old version, without the sort hint: `(:= <symbol> <term>)`
            // - and the new version, with the sort hint: `(:= (<symbol> <sort>) <term>)`
            // However, if "strict" parsing is enabled, we only allow the new version
            let (var, value, sort) =
                if !self.config.strict && matches!(self.current_token, Token::Symbol(_)) {
                    let var = self.expect_symbol()?;
                    let value = self.parse_term()?;
                    let sort = self.pool.sort(&value);
                    (var, value, sort)
                } else {
                    let (var, sort) = self.parse_sorted_var()?;
                    let value = self.parse_term_expecting_sort(&sort)?;
                    (var, value, sort)
                };
            self.declare_symbol(var, sort.clone());
            self.expect_token(Token::CloseParen)?;
            AnchorArg::Assign((var.to_owned(), sort), value)
        } else {
            let symbol = self.expect_symbol()?;
            let sort = self.parse_sort()?;
            self.declare_symbol(symbol, sort.clone());
            self.expect_token(Token::CloseParen)?;
            AnchorArg::Variable((symbol.to_owned(), sort))
        })
    }

    /// Parses a `declare-fun` proof command. Returns the function name and its sort. This method
    /// assumes that the `(` and `declare-fun` tokens were already consumed.
    fn parse_declare_fun(&mut self) -> CarcaraResult<(&'s str, Rc<Sort>)> {
        let name = self.expect_symbol()?;
        let sort = {
            self.expect_token(Token::OpenParen)?;
            let mut sorts = self.parse_sequence(Parser::parse_sort, false)?;
            sorts.push(self.parse_sort()?);
            if sorts.len() == 1 {
                sorts.into_iter().next().unwrap()
            } else {
                self.pool.add_sort(Sort::Function(sorts))
            }
        };
        self.expect_token(Token::CloseParen)?;
        Ok((name, sort))
    }

    /// Parses a declare-sort proof command. Returns the sort name and its arity. This method
    /// assumes that the `(` and `declare-sort` tokens were already consumed.
    fn parse_declare_sort(&mut self) -> CarcaraResult<(&'s str, usize)> {
        let name = self.expect_new_sort_name()?;
        let arity_pos = self.current_position;
        let arity = self.expect_numeral()?;
        self.expect_token(Token::CloseParen)?;
        let arity = arity
            .to_usize()
            .ok_or_else(|| self.err(ParserError::InvalidSortArity(arity), arity_pos))?;
        Ok((name, arity))
    }

    /// Parses a function declaration, of the form `(<symbol> (<sorted var>*) <sort>)`. If the
    /// parameter `consume_parens` is `false`, the opening and closing parentheses are not consumed
    fn parse_function_dec(
        &mut self,
        consume_parens: bool,
    ) -> CarcaraResult<(&'s str, Vec<(&'s str, Rc<Sort>)>, Rc<Sort>)> {
        if consume_parens {
            self.expect_token(Token::OpenParen)?;
        }
        let name = self.expect_symbol()?;
        self.expect_token(Token::OpenParen)?;
        let params = self.parse_sequence(Self::parse_sorted_var, false)?;
        let return_sort = self.parse_sort()?;
        if consume_parens {
            self.expect_token(Token::CloseParen)?;
        }
        Ok((name, params, return_sort))
    }

    /// Parses a `define-fun` proof command. Returns the function name and its definition. This
    /// method assumes that the `(` and `define-fun` tokens were already consumed.
    fn parse_define_fun(&mut self) -> CarcaraResult<(&'s str, FunctionDef<'s>)> {
        let (name, params, return_sort) = self.parse_function_dec(false)?;

        // In order to correctly parse the function body, we push a new scope to the symbol table
        // and add the functions arguments to it.
        self.state.symbol_table.push_scope();
        for (var, sort) in &params {
            self.declare_symbol(var, sort.clone());
        }
        let body = self.parse_term_expecting_sort(&return_sort)?;
        self.state.symbol_table.pop_scope();

        self.expect_token(Token::CloseParen)?;

        Ok((name, FunctionDef { params, body }))
    }

    /// Adds the premise corresponding to a `define-fun-rec` function definition.
    fn add_define_fun_rec_premise(
        &mut self,
        name: &'s str,
        params: Vec<(&'s str, Rc<Sort>)>,
        body: Rc<Term>,
    ) {
        let application = {
            let cached = HashCache::new(name);
            let func_term = self.state.symbol_table.get(&cached).unwrap().1.clone();
            if params.is_empty() {
                func_term
            } else {
                let args = params
                    .iter()
                    .map(|(name, sort)| self.pool.add(Term::new_var(*name, sort.clone())))
                    .collect();
                self.pool.add(Term::App(func_term, args))
            }
        };
        let equality_term = build_term!(self.pool, (= {application} {body}));
        let premise = if params.is_empty() {
            equality_term
        } else {
            let bindings = BindingList(
                params
                    .into_iter()
                    .map(|(name, sort)| (name.to_owned(), sort))
                    .collect(),
            );
            self.pool
                .add(Term::Binder(Binder::Forall, bindings, equality_term))
        };
        self.premises().insert(premise);
    }

    /// Parses a `define-fun-rec`/`define-funs-rec` command. Inserts the function names into the
    /// symbol table, and adds the appropriate premises. This method assumes the `(` and
    /// `define-fun-rec`/`define-funs-rec` tokens were already consumed.
    fn parse_define_fun_rec(&mut self, is_multiple: bool) -> CarcaraResult<()> {
        let declarations = if is_multiple {
            self.expect_token(Token::OpenParen)?;
            self.parse_sequence(|p| p.parse_function_dec(true), true)?
        } else {
            vec![self.parse_function_dec(false)?]
        };

        for (name, params, return_sort) in &declarations {
            let sort = if params.is_empty() {
                return_sort.clone()
            } else {
                let mut param_sorts: Vec<_> = params.iter().map(|(_, sort)| sort.clone()).collect();
                param_sorts.push(return_sort.clone());
                self.pool.add_sort(Sort::Function(param_sorts))
            };
            self.declare_symbol(name, sort);
        }

        if is_multiple {
            self.expect_token(Token::OpenParen)?;
        }
        for (name, params, return_sort) in declarations {
            self.state.symbol_table.push_scope();
            for (var, sort) in &params {
                self.declare_symbol(var, sort.clone());
            }
            let body = self.parse_term_expecting_sort(&return_sort)?;
            self.state.symbol_table.pop_scope();

            self.add_define_fun_rec_premise(name, params, body);
        }
        if is_multiple {
            self.expect_token(Token::CloseParen)?;
        }
        self.expect_token(Token::CloseParen)?;

        Ok(())
    }

    /// Parses a `define-sort` proof command. Returns the sort name and its definition. This method
    /// assumes that the `(` and `define-sort` tokens were already consumed.
    fn parse_define_sort(&mut self) -> CarcaraResult<(&'s str, SortDef)> {
        let name = self.expect_new_sort_name()?;
        self.expect_token(Token::OpenParen)?;

        // In order to correctly parse the sort definition, we push a new scope to the symbol table
        // and add the sort parameters to it.
        self.state.symbol_table.push_scope();
        let params = self.parse_sequence(
            |p| {
                let name = p.expect_symbol()?;
                let sort = p.pool.add_sort(Sort::Type);
                p.declare_symbol(name, sort);
                Ok(name.to_owned())
            },
            false,
        )?;

        let body = self.parse_sort()?;
        self.state.symbol_table.pop_scope();

        self.expect_token(Token::CloseParen)?;

        Ok((name, SortDef { params, body }))
    }

    /// Parses a clause of the form `(cl <term>*)`.
    fn parse_clause(&mut self) -> CarcaraResult<Vec<Rc<Term>>> {
        self.expect_token(Token::OpenParen)?;
        self.expect_token(Token::ReservedWord(Reserved::Cl))?;
        self.parse_sequence(|p| p.parse_term_expecting_sort(&Sort::Bool), false)
    }

    /// Parses a sorted variable of the form `(<symbol> <sort>)`.
    fn parse_sorted_var(&mut self) -> CarcaraResult<(&'s str, Rc<Sort>)> {
        self.expect_token(Token::OpenParen)?;
        let symbol = self.expect_symbol()?;
        let sort = self.parse_sort()?;
        self.expect_token(Token::CloseParen)?;
        Ok((symbol, sort))
    }

    /// Parses a term.
    pub fn parse_term(&mut self) -> CarcaraResult<Rc<Term>> {
        let term = match self.next_token()? {
            (Token::Bitvector(value, width), _) => Term::new_bv(value, width),
            (Token::Numeral(n), _) if self.interpret_ints_as_reals() => Term::new_real(n),
            (Token::Numeral(n), _) => Term::new_int(n),
            (Token::Decimal(r), _) => Term::new_real(r),
            (Token::String(s), _) => Term::new_string(s),
            (Token::Symbol(s), pos) => {
                // Check to see if there is a nullary function defined with this name
                return if let Some(func) = self.state.function_defs.get(s) {
                    func.apply(self.pool, Vec::new())
                        .map_err(|err| self.err(err, pos))
                } else if let Ok(op) = Operator::from_str(s)
                    // Declared symbols shadow built-in operators
                    && self.get_symbol(s).is_none()
                {
                    self.make_op(op, Vec::new())
                        .map_err(|err| self.err(err, pos))
                } else {
                    self.make_var(s).map_err(|err| self.err(err, pos))
                };
            }
            (Token::OpenParen, _) => return self.parse_application(),
            (other, pos) => {
                return Err(self.err(ParserError::UnexpectedToken(other.to_string()), pos));
            }
        };
        Ok(self.pool.add(term))
    }

    /// Parses a term and checks that its sort matches the expected sort. If not, returns an error.
    fn parse_term_expecting_sort(&mut self, expected_sort: &Sort) -> CarcaraResult<Rc<Term>> {
        let pos = self.current_position;
        let term = self.parse_term()?;
        self.check_sort_eq(expected_sort, &self.pool.sort(&term))
            .map_err(|e| self.err(e, pos))?;
        Ok(term)
    }

    /// Parses a binder term. This method assumes that the `(` and binder tokens were
    /// already consumed.
    fn parse_binder(&mut self, binder: Binder) -> CarcaraResult<Rc<Term>> {
        self.expect_token(Token::OpenParen)?;
        self.state.symbol_table.push_scope();
        let bindings = if binder == Binder::Choice {
            let (var, sort) = self.parse_sorted_var()?;
            self.declare_symbol(var, sort.clone());
            self.expect_token(Token::CloseParen)?;
            BindingList(vec![(var.to_owned(), sort)])
        } else {
            BindingList(self.parse_sequence(
                |p| {
                    let (var, sort) = p.parse_sorted_var()?;
                    p.declare_symbol(var, sort.clone());
                    Ok((var.to_owned(), sort))
                },
                true,
            )?)
        };
        let term = match binder {
            Binder::Lambda => self.parse_term()?,
            _ => self.parse_term_expecting_sort(&Sort::Bool)?,
        };
        self.state.symbol_table.pop_scope();
        self.expect_token(Token::CloseParen)?;
        Ok(self.pool.add(Term::Binder(binder, bindings, term)))
    }

    /// Parses a `let` term. This method assumes that the `(` and `let` tokens were already
    /// consumed.
    fn parse_let_term(&mut self, expand: bool) -> CarcaraResult<Rc<Term>> {
        self.expect_token(Token::OpenParen)?;

        // Since the let binding semantics is *simultaneous*, we first parse all bindings, and only
        // then add them to the symbol table.
        let bindings = self.parse_sequence(
            |p| {
                p.expect_token(Token::OpenParen)?;
                let name = p.expect_symbol()?;
                let value = p.parse_term()?;
                p.expect_token(Token::CloseParen)?;
                Ok((name, value))
            },
            true,
        )?;

        self.state.symbol_table.push_scope();
        for (name, value) in &bindings {
            let sort = self.pool.sort(value);
            self.declare_symbol(name, sort);
        }

        let inner = self.parse_term()?;
        self.expect_token(Token::CloseParen)?;

        self.state.symbol_table.pop_scope();

        if expand {
            let substitution = bindings
                .into_iter()
                .map(|(name, value)| {
                    let var = Term::new_var(name, self.pool.sort(&value));
                    (self.pool.add(var), value)
                })
                .collect();

            let result = Substitution::new(self.pool, substitution)
                .unwrap()
                .apply(self.pool, &inner);

            Ok(result)
        } else {
            let bindings = bindings
                .into_iter()
                .map(|(name, value)| (name.to_owned(), value))
                .collect();
            Ok(self.pool.add(Term::Let(BindingList(bindings), inner)))
        }
    }

    /// Parses an annotated term, of the form `(! <term> <attribute>+)`. This method assumes that
    /// the `(` and `!` tokens were already consumed.
    ///
    /// The two supported attributes are `:named` and `:pattern`, though the latter is ignored. If
    /// any other attribute is present, an error will be returned.
    fn parse_annotated_term(&mut self) -> CarcaraResult<Rc<Term>> {
        let inner = self.parse_term()?;
        self.parse_sequence(
            |p| {
                let attribute = p.expect_any_keyword()?;
                match attribute {
                    "named" => {
                        // If the term has a `:named` attribute, we introduce a new nullary function
                        // definition that maps the name to the term
                        let name = p.expect_symbol()?;
                        let func_def = FunctionDef {
                            params: Vec::new(),
                            body: inner.clone(),
                        };
                        p.state.function_defs.insert(name, func_def);
                        Ok(())
                    }

                    // We allow unknown attributes, and just ignore them
                    _ => match p.current_token {
                        // If the argument is a list, we consume it until the `)` token
                        Token::OpenParen => {
                            p.next_token()?;
                            p.ignore_until_close_parens()
                        }

                        // If the attribute has no argument, we don't do anything
                        Token::Keyword(_) | Token::CloseParen | Token::Eof => Ok(()),

                        // If the argument is a single token, we consume it
                        _ => {
                            p.next_token()?;
                            Ok(())
                        }
                    },
                }
            },
            true,
        )?;
        Ok(inner)
    }

    fn parse_indexed_operator(&mut self) -> CarcaraResult<(ParamOperator, Vec<Rc<Term>>)> {
        let op_symbol = self.expect_symbol()?;

        // In `(_ bvN w)`, the constant's value is part of the symbol
        if let Some(value) = op_symbol.strip_prefix("bv")
            && !value.is_empty()
            && value.chars().all(|c| c.is_ascii_digit())
        {
            let value = self
                .pool
                .add(Term::new_int(value.parse::<Integer>().unwrap()));
            let mut op_args = vec![value];
            op_args.extend(self.parse_indexed_op_args()?);
            return Ok((ParamOperator::BvConst, op_args));
        }

        let op = ParamOperator::from_str(op_symbol).map_err(|_| {
            self.err(
                ParserError::InvalidIndexedOp(op_symbol.to_owned()),
                self.current_position,
            )
        })?;
        if op == ParamOperator::Tester {
            let cons = self.parse_term()?;
            self.expect_token(Token::CloseParen)?;
            return Ok((op, vec![cons]));
        }
        Ok((op, self.parse_indexed_op_args()?))
    }

    /// Parses the `op_args` of an indexed operator, up to the closing parenthesis. Each argument
    /// must be an integer constant.
    fn parse_indexed_op_args(&mut self) -> CarcaraResult<Vec<Rc<Term>>> {
        let args = self.parse_sequence(Self::parse_term, true)?;
        let mut result = Vec::with_capacity(args.len());
        for arg in args {
            let Some(i) = arg.as_signed_integer() else {
                let e = ParserError::ExpectedIntegerConstant(arg);
                return Err(self.err(e, self.current_position));
            };
            result.push(self.pool.add(Term::new_int(i)));
        }
        Ok(result)
    }

    /// Parses any term that starts with `(`, that is, any term that is not a constant or a
    /// variable. This method assumes that the `(` token was already consumed.
    fn parse_application(&mut self) -> CarcaraResult<Rc<Term>> {
        let head_pos = self.current_position;
        match &self.current_token {
            &Token::ReservedWord(reserved) => {
                self.next_token()?;
                match reserved {
                    Reserved::Underscore => {
                        let (op, op_args) = self.parse_indexed_operator()?;
                        self.make_indexed_op(op, op_args, Vec::new())
                            .map_err(|err| self.err(err, head_pos))
                    }
                    Reserved::As => {
                        let op_symbol = self.expect_symbol()?;
                        if let Ok(op) = QualifiedOperator::from_str(op_symbol) {
                            let sort = self.parse_sort()?;
                            self.expect_token(Token::CloseParen)?;
                            self.make_qualified_op(op, sort, Vec::new())
                                .map_err(|err| self.err(err, head_pos))
                        } else {
                            let var = self
                                .make_var(op_symbol)
                                .map_err(|err| self.err(err, self.current_position))?;
                            let var_sort = self.pool.sort(&var);
                            if var_sort.is_par() {
                                let sort = self.parse_sort()?;
                                self.expect_token(Token::CloseParen)?;
                                // TODO test unification
                                // if types are unifiable, create variable with sort
                                Ok(self.pool.add(Term::new_var(op_symbol, sort)))
                            } else {
                                Err(self.err(
                                    ParserError::InvalidQualifiedOp(op_symbol.to_owned()),
                                    self.current_position,
                                ))
                            }
                        }
                    }
                    Reserved::Match => self.parse_match(),
                    Reserved::Exists => self.parse_binder(Binder::Exists),
                    Reserved::Forall => self.parse_binder(Binder::Forall),
                    Reserved::Choice => self.parse_binder(Binder::Choice),
                    Reserved::Lambda => self.parse_binder(Binder::Lambda),
                    Reserved::Bang => self.parse_annotated_term(),
                    Reserved::Let => self.parse_let_term(self.config.expand_lets),
                    Reserved::Cl => {
                        let args = self.parse_sequence(Self::parse_term, false)?;
                        self.make_op(Operator::Cl, args)
                            .map_err(|err| self.err(err, head_pos))
                    }
                    _ => {
                        Err(self.err(ParserError::UnexpectedToken(reserved.to_string()), head_pos))
                    }
                }
            }
            Token::Symbol(s) if self.state.function_defs.contains_key(s) => {
                let head_pos = self.current_position;
                let func_name = self.expect_symbol()?;
                let args = self.parse_sequence(Self::parse_term, true)?;
                let func = &self.state.function_defs[&func_name];

                func.apply(self.pool, args)
                    .map_err(|err| self.err(err, head_pos))
            }
            // Declared symbols shadow built-in operators
            Token::Symbol(s) if self.get_symbol(s).is_some() => {
                let func = self.parse_term()?;
                let args = self.parse_sequence(Self::parse_term, true)?;
                self.make_app(func, args)
                    .map_err(|err| self.err(err, head_pos))
            }
            // Here, I would like to use an `if let` guard, like:
            //
            //     Token::Symbol(s) if let Ok(operator) = Operator::from_str(s) => { ... }
            //
            // However, `if let` guards are still nightly only. For more info, see:
            // https://github.com/rust-lang/rust/issues/51114
            Token::Symbol(s) if Operator::from_str(s).is_ok() => {
                let operator = Operator::from_str(s).unwrap();
                self.next_token()?;
                let args = self.parse_sequence(Self::parse_term, true)?;
                self.make_op(operator, args)
                    .map_err(|err| self.err(err, head_pos))
            }
            Token::Symbol(s)
                if ParamOperator::from_str(s).is_ok()
                    && self.config.allow_higher_order_indexed_ops =>
            {
                let op = ParamOperator::from_str(s).unwrap();
                self.next_token()?;
                let mut op_args = self.parse_sequence(Self::parse_term, true)?;
                assert_num_args(&op_args, op.num_op_args()..)
                    .map_err(|err| self.err(err, head_pos))?;
                let args = op_args.split_off(op.num_op_args());
                self.make_indexed_op(op, op_args, args)
                    .map_err(|err| self.err(err, head_pos))
            }
            Token::Symbol(s) if *s == "eo" => {
                self.expect_token(Token::Symbol("eo"))?;
                self.expect_token(Token::Keyword(""))?;
                self.expect_token(Token::Keyword("define"))?;

                // `eo::define` is basically an alias to `let`, but always expands
                self.parse_let_term(true)
            }
            Token::OpenParen => {
                self.next_token()?;
                match self.current_token {
                    Token::ReservedWord(Reserved::Underscore) => {
                        self.next_token()?;
                        let (op, op_args) = self.parse_indexed_operator()?;
                        let args = self.parse_sequence(Self::parse_term, true)?;
                        self.make_indexed_op(op, op_args, args)
                            .map_err(|err| self.err(err, head_pos))
                    }
                    Token::ReservedWord(Reserved::As) => {
                        self.next_token()?;
                        let op_symbol = self.expect_symbol()?;
                        if let Ok(op) = QualifiedOperator::from_str(op_symbol) {
                            let sort = self.parse_sort()?;
                            self.expect_token(Token::CloseParen)?;
                            let args = self.parse_sequence(Self::parse_term, true)?;
                            self.make_qualified_op(op, sort, args)
                                .map_err(|err| self.err(err, head_pos))
                        } else {
                            let var = self
                                .make_var(op_symbol)
                                .map_err(|err| self.err(err, self.current_position))?;
                            let var_sort = self.pool.sort(&var);
                            if let Sort::Par(vars, f_sort) = var_sort.as_ref()
                                && let Sort::Function(sorts) = f_sort.as_ref()
                            {
                                let sort = self.parse_sort()?;
                                self.expect_token(Token::CloseParen)?;
                                // unify return sort with as_sort
                                let ret_sort = sorts.last().unwrap();
                                let mut map = RapidHashMap::new();
                                if !ret_sort.match_with(vars, &sort, &mut map) {
                                    return Err(self.err(
                                        ParserError::IncompatibleSorts(
                                            ret_sort.clone(),
                                            sort.clone(),
                                        ),
                                        self.current_position,
                                    ));
                                }
                                // if types are unifiable, create variable with sort after applying the substitution
                                let result = SortSubstitution::new(map).apply(self.pool, &var_sort);
                                let func = self.pool.add(Term::new_var(op_symbol, result));
                                // now apply it to args
                                let args = self.parse_sequence(Self::parse_term, true)?;
                                return self
                                    .make_app(func, args)
                                    .map_err(|err| self.err(err, head_pos));
                            }
                            Err(self.err(
                                ParserError::InvalidQualifiedOp(op_symbol.to_owned()),
                                self.current_position,
                            ))
                        }
                    }
                    _ => {
                        let func = self.parse_application()?;
                        let args = self.parse_sequence(Self::parse_term, true)?;
                        self.make_app(func, args)
                            .map_err(|err| self.err(err, head_pos))
                    }
                }
            }
            _ => {
                let func = self.parse_term()?;
                let args = self.parse_sequence(Self::parse_term, true)?;
                self.make_app(func, args)
                    .map_err(|err| self.err(err, head_pos))
            }
        }
    }

    fn make_sort(&mut self, name: &'s str, args: Vec<Rc<Sort>>) -> Result<Rc<Sort>, ParserError> {
        // Declared sorts shadow built-in sorts from the sets and relations extension
        let is_declared = self.state.sort_declarations.contains_key(&name)
            || self.state.datatype_declarations.get(&name).is_some()
            || self.state.sort_defs.contains_key(&name);
        let sort = match name {
            "->" => Sort::Function(args),
            "Bool" | "Int" | "Real" | "String" | "RegLan" | "Type" if !args.is_empty() => {
                return Err(ParserError::WrongNumberOfArgs(0.into(), args.len()));
            }
            "Bool" => Sort::Bool,
            "Int" => Sort::Int,
            "Real" => Sort::Real,
            "String" => Sort::String,
            "RegLan" => Sort::RegLan,
            "Type" => Sort::Type,
            "Array" => match args.as_slice() {
                [x, y] => Sort::Array(x.clone(), y.clone()),
                _ => return Err(ParserError::WrongNumberOfArgs(2.into(), args.len())),
            },
            "rare-list" | "RareList" => match args.as_slice() {
                [] => Sort::Var("?".to_owned()),
                [s] => return Ok(s.clone()),
                _ => return Err(ParserError::WrongNumberOfArgs(1.into(), args.len())),
            },

            // From sets and relations extension
            "Set" if !is_declared => {
                assert_num_args(&args, 1)?;
                Sort::Set(args[0].clone())
            }
            "Tuple" if !is_declared => {
                assert_num_args(&args, 1..)?;
                Sort::Tuple(args)
            }
            "UnitTuple" if !is_declared => {
                assert_num_args(&args, 0)?;
                Sort::Tuple(Vec::new())
            }
            "Relation" if !is_declared => {
                assert_num_args(&args, 1..)?;
                Sort::Set(self.pool.add_sort(Sort::Tuple(args)))
            }

            // Local sort parameter
            other if self.has_sort_symbol(other) => Sort::Var(other.to_owned()),

            // Local sort parameter, but with leading `@` implicitly removed
            other
                if self.config.implicit_at_sort_alias
                    && self.has_sort_symbol(&format!("@{}", other)) =>
            {
                Sort::Var(other.to_owned())
            }

            // Sort definition, from `define-sort`
            other if self.state.sort_defs.contains_key(other) => {
                let def = &self.state.sort_defs[other];
                return if def.params.len() != args.len() {
                    Err(ParserError::WrongNumberOfArgs(
                        def.params.len().into(),
                        args.len(),
                    ))
                } else if def.params.is_empty() {
                    Ok(def.body.clone())
                } else {
                    let substitution = def.params.iter().cloned().zip(args).collect();
                    let result = SortSubstitution::new(substitution).apply(self.pool, &def.body);
                    Ok(result)
                };
            }

            // Datatype sort, from `declare-datatype(s)`
            other if self.state.datatype_declarations.get(other).is_some() => {
                let arity = self.state.datatype_declarations.get(other).unwrap();
                if *arity == args.len() {
                    Sort::Datatype { name: name.into(), args }
                } else {
                    return Err(ParserError::WrongNumberOfArgs((*arity).into(), args.len()));
                }
            }

            // Sort declaration, from `declare-sort`
            other if self.state.sort_declarations.contains_key(other) => {
                let (arity, cached) = &self.state.sort_declarations[other];
                if *arity == args.len() {
                    if let Some(cached) = cached {
                        return Ok(cached.clone());
                    }
                    Sort::Atom(name.into(), args.into_boxed_slice())
                } else {
                    return Err(ParserError::WrongNumberOfArgs((*arity).into(), args.len()));
                }
            }

            // Unknown
            _ => return Err(ParserError::UndefinedSort(name.to_owned())),
        };
        Ok(self.pool.add_sort(sort))
    }

    fn make_indexed_sort(
        &mut self,
        name: &str,
        args: Vec<Rc<Term>>,
    ) -> Result<Rc<Sort>, ParserError> {
        match name {
            "BitVec" => {
                if args.len() != 1 {
                    return Err(ParserError::WrongNumberOfArgs(1.into(), args.len()));
                }
                let sort = if let Some(width) = args[0].as_integer() {
                    assert_indexed_op_args_value(&args, BV_WIDTH_RANGE)?;
                    Sort::BitVec(width.to_u32().unwrap())
                } else if self.config.allow_parametric_bitvec_widths {
                    Sort::ParamBitVec
                } else {
                    return Err(ParserError::ExpectedIntegerConstant(args[0].clone()));
                };
                Ok(self.pool.add_sort(sort))
            }
            _ => Err(ParserError::UndefinedSort(name.to_owned())),
        }
    }

    /// Parses a sort.
    fn parse_sort(&mut self) -> CarcaraResult<Rc<Sort>> {
        let pos = self.current_position;
        let (name, args) = match self.next_token()?.0 {
            Token::Symbol(s) => (s, Vec::new()),
            Token::OpenParen if self.current_token == Token::ReservedWord(Reserved::Underscore) => {
                self.next_token()?;
                let name = self.expect_symbol()?;
                let args = self.parse_sequence(Self::parse_term, true)?;
                return self
                    .make_indexed_sort(name, args)
                    .map_err(|e| self.err(e, pos));
            }
            Token::OpenParen => {
                let name = self.expect_symbol()?;

                // Currently `BitVec` is the only indexed/dependently typed sort
                if name == "BitVec" && self.config.allow_higher_order_indexed_ops {
                    let args = self.parse_sequence(Self::parse_term, true)?;
                    return self
                        .make_indexed_sort(name, args)
                        .map_err(|e| self.err(e, pos));
                }
                let args = self.parse_sequence(Parser::parse_sort, true)?;
                (name, args)
            }
            other => {
                return Err(self.err(ParserError::UnexpectedToken(other.to_string()), pos));
            }
        };
        self.make_sort(name, args).map_err(|e| self.err(e, pos))
    }
}
