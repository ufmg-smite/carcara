//! In addition to the parser tests, this module contains some parsing functions that can be
//! useful in tests, and are intended to be used in other modules.
#![cfg(test)]

use super::*;
use crate::ast::{build_sort, pool::Pool};
use rug::Rational;

const ERROR_MESSAGE: &str = "parser error during test";

// Some tests need function definitions to be applied
const TEST_CONFIG: Config = Config::new().apply_function_defs(true);

pub fn parse_terms<const N: usize>(
    pool: &mut Pool,
    definitions: &str,
    terms: [&str; N],
) -> [Rc<Term>; N] {
    let mut parser = Parser::new(pool, TEST_CONFIG, definitions.into()).expect(ERROR_MESSAGE);
    parser.parse_problem().expect(ERROR_MESSAGE);

    terms.map(|s| {
        parser.reset(s.into()).expect(ERROR_MESSAGE);
        parser.parse_term().expect(ERROR_MESSAGE)
    })
}

pub fn parse_term(pool: &mut Pool, input: &str) -> Rc<Term> {
    parse_term_with_config(pool, TEST_CONFIG, input)
}

/// Same as [`parse_term`], but uses the given parser configuration.
pub fn parse_term_with_config(pool: &mut Pool, config: Config, input: &str) -> Rc<Term> {
    Parser::new(pool, config, input.into())
        .and_then(|mut parser| parser.parse_term())
        .expect(ERROR_MESSAGE)
}

/// Tries to parse a term from a `&str`, expecting it to fail. Returns the error encountered, or
/// panics if no error is encountered.
pub fn parse_term_err(input: &str) -> Error {
    parse_term_err_with_config(TEST_CONFIG, input)
}

/// Same as [`parse_term_err`], but uses the given parser configuration.
pub fn parse_term_err_with_config(config: Config, input: &str) -> Error {
    let mut pool = Pool::new();
    Parser::new(&mut pool, config, input.into())
        .and_then(|mut p| p.parse_term())
        .expect_err("expected error")
}

/// Parses a proof from a `&str`. Panics if any error is encountered.
pub fn parse_proof(pool: &mut Pool, input: &str) -> Proof {
    Parser::new(pool, TEST_CONFIG, input.into())
        .expect(ERROR_MESSAGE)
        .parse_proof()
        .expect(ERROR_MESSAGE)
}

/// Tries to parse a proof from a `&str`, expecting it to fail. Returns the error encountered, or
/// panics if no error is encountered.
pub fn parse_proof_err(pool: &mut Pool, input: &str) -> Error {
    Parser::new(pool, TEST_CONFIG, input.into())
        .and_then(|mut p| p.parse_proof())
        .expect_err("expected error")
}

/// Parses a problem from a `&str`. Panics if any error is encountered.
fn parse_problem(pool: &mut Pool, input: &str) -> Problem {
    Parser::new(pool, TEST_CONFIG, input.into())
        .expect(ERROR_MESSAGE)
        .parse_problem()
        .expect(ERROR_MESSAGE)
}

fn run_parser_tests(pool: &mut Pool, cases: &[(&str, Term)]) {
    for (case, expected) in cases {
        let got = parse_term(pool, case);
        assert_eq!(expected, &*got);
    }
}

#[test]
fn test_hash_consing() {
    use indexmap::IndexSet;

    let mut pool = Pool::new();
    let input = "(-
        (-
            (+ 1 2)
            (* (+ 1 2) (+ 1 2))
        )
        (* 2 2)
    )";
    let mut parser = Parser::new(&mut pool, Config::new(), input.into()).unwrap();
    parser.parse_term().unwrap();

    // We expect this input to result in 7 unique terms after parsing:
    //   1
    //   2
    //   (+ 1 2)
    //   (* (+ 1 2) (+ 1 2))
    //   (- (+ 1 2) (* ...))
    //   (* 2 2)
    //   (- (- ...) (* 2 2))
    let expected = vec![
        "1",
        "2",
        "(+ 1 2)",
        "(* (+ 1 2) (+ 1 2))",
        "(- (+ 1 2) (* (+ 1 2) (+ 1 2)))",
        "(* 2 2)",
        "(- (- (+ 1 2) (* (+ 1 2) (+ 1 2))) (* 2 2))",
    ]
    .into_iter()
    .collect::<IndexSet<&str>>();

    let pool_terms = pool.terms.into_vec();
    assert_eq!(pool_terms.len(), expected.len());
    for got in pool_terms {
        let formatted: &str = &format!("{:#}", got);
        assert!(expected.contains(formatted), "{}", formatted);
    }
}

#[test]
fn test_constant_terms() {
    let mut p = Pool::new();
    assert_eq!(Term::new_int(42), *parse_term(&mut p, "42"));
    assert_eq!(Term::new_real((3, 2)), *parse_term(&mut p, "1.5"));
    assert_eq!(Term::new_string("foo"), *parse_term(&mut p, "\"foo\""));
    assert_eq!(Term::new_bv(0, 4), *parse_term(&mut p, "(_ bv0 4)"));
    assert_eq!(Term::new_bv(255, 8), *parse_term(&mut p, "(_ bv255 8)"));
    assert_eq!(Term::new_bv(0, 8), *parse_term(&mut p, "(_ bv256 8)"));
    assert_eq!(Term::new_bv(44, 8), *parse_term(&mut p, "(_ bv300 8)"));
}

#[test]
fn test_arithmetic_ops() {
    let mut p = Pool::new();
    let [one, two, three, five, seven] = [1, 2, 3, 5, 7].map(|n| p.add(Term::new_int(n)));
    let cases = [
        (
            "(+ 2 3)",
            Term::Op(Operator::Add, vec![two.clone(), three.clone()]),
        ),
        (
            "(* 2 3 5 7)",
            Term::Op(
                Operator::Mult,
                vec![two.clone(), three, five.clone(), seven],
            ),
        ),
        ("(- 5)", Term::Op(Operator::Sub, vec![five])),
        ("(- (+ 1 1) 2)", {
            let one_plus_one = p.add(Term::Op(Operator::Add, vec![one.clone(), one]));
            Term::Op(Operator::Sub, vec![one_plus_one, two])
        }),
    ];
    run_parser_tests(&mut p, &cases);

    assert!(matches!(
        parse_term_err("(+ (- 1 2) (* 3.0 4.2))"),
        Error::Parser(ParserError::SortError(_), _, _),
    ));

    // A division of two integer constants is interpreted as a rational literal, but only if it
    // has exactly two arguments
    let config = TEST_CONFIG.allow_int_real_subtyping(true);
    assert_eq!(
        *parse_term_with_config(&mut p, config, "(/ 1 2)"),
        Term::new_real(Rational::from((1, 2))),
    );
    assert!(matches!(
        parse_term_with_config(&mut p, config, "(/ 1 2 5)").as_ref(),
        Term::Op(Operator::RealDiv, args) if args.len() == 3,
    ));
}

#[test]
fn test_logic_ops() {
    let mut p = Pool::new();
    let [zero, one, two, three, four] = [0, 1, 2, 3, 4].map(|n| p.add(Term::new_int(n)));
    let cases = [
        (
            "(and true false)",
            Term::Op(Operator::And, vec![p.bool_true(), p.bool_false()]),
        ),
        (
            "(or true true false)",
            Term::Op(
                Operator::Or,
                vec![p.bool_true(), p.bool_true(), p.bool_false()],
            ),
        ),
        ("(and true)", Term::Op(Operator::And, vec![p.bool_true()])),
        ("(or true (and false false))", {
            let false_and_false = Term::Op(Operator::And, vec![p.bool_false(), p.bool_false()]);
            Term::Op(Operator::Or, vec![p.bool_true(), p.add(false_and_false)])
        }),
        (
            "(xor true false false)",
            Term::Op(
                Operator::Xor,
                vec![p.bool_true(), p.bool_false(), p.bool_false()],
            ),
        ),
        (
            "(= 2 3)",
            Term::Op(Operator::Equals, vec![two.clone(), three]),
        ),
        ("(not false)", Term::Op(Operator::Not, vec![p.bool_false()])),
        (
            "(distinct 4 2)",
            Term::Op(Operator::Distinct, vec![four, two]),
        ),
        ("(=> (= 0 1) true false)", {
            let zero_equals_one = p.add(Term::Op(Operator::Equals, vec![zero, one]));
            Term::Op(
                Operator::Implies,
                vec![zero_equals_one, p.bool_true(), p.bool_false()],
            )
        }),
    ];
    run_parser_tests(&mut p, &cases);

    assert!(matches!(
        parse_term_err("(or true 1.2)"),
        Error::Parser(ParserError::SortError(_), _, _),
    ));
    assert!(matches!(
        parse_term_err("(= 10 10.0)"),
        Error::Parser(ParserError::SortError(_), _, _),
    ));
    assert!(matches!(
        parse_term_err("(not 1 2 3)"),
        Error::Parser(ParserError::WrongNumberOfArgs(_, 3), _, _),
    ));
    assert!(matches!(
        parse_term_err("(distinct 2 1.0)"),
        Error::Parser(ParserError::SortError(_), _, _),
    ));
    assert!(matches!(
        parse_term_err("(distinct 0)"),
        Error::Parser(ParserError::WrongNumberOfArgs(_, 1), _, _),
    ));
    assert!(matches!(
        parse_term_err("(=> true 0)"),
        Error::Parser(ParserError::SortError(_), _, _),
    ));
}

#[test]
fn test_ite() {
    let mut p = Pool::new();
    let [one, two, three] = [1, 2, 3].map(|n| p.add(Term::new_int(n)));
    let cases = [
        (
            "(ite true 2 3)",
            Term::Op(Operator::Ite, vec![p.bool_true(), two.clone(), three]),
        ),
        ("(ite (not true) 2 (ite false 2 1))", {
            let not_true = Term::Op(Operator::Not, vec![p.bool_true()]);
            let ite = Term::Op(Operator::Ite, vec![p.bool_false(), two.clone(), one]);
            Term::Op(Operator::Ite, vec![p.add(not_true), two, p.add(ite)])
        }),
    ];
    run_parser_tests(&mut p, &cases);

    assert!(matches!(
        parse_term_err("(ite true 0)"),
        Error::Parser(ParserError::WrongNumberOfArgs(_, 2), _, _),
    ));
    assert!(matches!(
        parse_term_err("(ite 0 1 2)"),
        Error::Parser(ParserError::SortError(_), _, _),
    ));
    assert!(matches!(
        parse_term_err("(ite false 10 10.0)"),
        Error::Parser(ParserError::SortError(_), _, _),
    ));
}

#[test]
fn test_quantifiers() {
    let mut p = Pool::new();
    let bool_sort = p.add_sort(Sort::Bool);
    let real_sort = p.add_sort(Sort::Real);
    let cases = [
        ("(exists ((p Bool)) p)", {
            let inner = p.add(Term::new_var("p", bool_sort.clone()));
            Term::Binder(
                Binder::Exists,
                BindingList(vec![("p".into(), bool_sort)]),
                inner,
            )
        }),
        ("(forall ((x Real) (y Real)) (= (+ x y) 0.0))", {
            let [x, y] = ["x", "y"].map(|s| p.add(Term::new_var(s, real_sort.clone())));
            let x_plus_y = p.add(Term::Op(Operator::Add, vec![x, y]));
            let zero = p.add(Term::new_real(0));
            let inner = p.add(Term::Op(Operator::Equals, vec![x_plus_y, zero]));
            Term::Binder(
                Binder::Forall,
                BindingList(vec![
                    ("x".into(), real_sort.clone()),
                    ("y".into(), real_sort),
                ]),
                inner,
            )
        }),
    ];
    run_parser_tests(&mut p, &cases);
    assert!(matches!(
        parse_term_err("(exists () true)"),
        Error::Parser(ParserError::EmptySequence, _, _),
    ));
    assert!(matches!(
        parse_term_err("(forall ((x Int)) (+ x x)"),
        Error::Parser(ParserError::SortError(_), _, _),
    ));
}

#[test]
fn test_choice_terms() {
    let mut p = Pool::new();
    let bool_sort = p.add_sort(Sort::Bool);
    let int_sort = p.add_sort(Sort::Int);
    let cases = [
        ("(choice ((p Bool)) p)", {
            let inner = p.add(Term::new_var("p", bool_sort.clone()));
            let bindings = BindingList(vec![("p".into(), bool_sort)]);
            Term::Binder(Binder::Choice, bindings, inner)
        }),
        ("(choice ((x Int)) (= x 0))", {
            let x = p.add(Term::new_var("x", int_sort.clone()));
            let zero = p.add(Term::new_int(0));
            let inner = p.add(Term::Op(Operator::Equals, vec![x, zero]));
            let bindings = BindingList(vec![("x".into(), int_sort)]);
            Term::Binder(Binder::Choice, bindings, inner)
        }),
    ];
    run_parser_tests(&mut p, &cases);
    assert!(matches!(
        parse_term_err("(choice () false)"),
        Error::Parser(ParserError::UnexpectedToken(_), _, _),
    ));
    assert!(matches!(
        parse_term_err("(choice ((x Int) (y Int)) (= x y))"),
        Error::Parser(ParserError::UnexpectedToken(_), _, _),
    ));
}

#[test]
fn test_let_terms() {
    let mut p = Pool::new();
    let bool_sort = p.add_sort(Sort::Bool);
    let int_sort = p.add_sort(Sort::Int);
    let cases = [
        ("(let ((p false)) p)", {
            let inner = p.add(Term::new_var("p", bool_sort));
            Term::Let(BindingList(vec![("p".into(), p.bool_false())]), inner)
        }),
        ("(let ((x 1) (y 2)) (+ x y))", {
            let [one, two] = [1, 2].map(|n| p.add(Term::new_int(n)));
            let [x, y] = ["x", "y"].map(|s| p.add(Term::new_var(s, int_sort.clone())));
            let inner = p.add(Term::Op(Operator::Add, vec![x, y]));
            Term::Let(
                BindingList(vec![("x".into(), one), ("y".into(), two)]),
                inner,
            )
        }),
    ];
    run_parser_tests(&mut p, &cases);
    assert!(matches!(
        parse_term_err("(let () 0)"),
        Error::Parser(ParserError::EmptySequence, _, _),
    ));
}

#[test]
fn test_lambda_terms() {
    let mut p = Pool::new();
    let int_sort = p.add_sort(Sort::Int);
    let cases = [
        ("(lambda ((x Int)) x)", {
            let x = p.add(Term::new_var("x", int_sort.clone()));
            let bindings = BindingList(vec![("x".into(), int_sort.clone())]);
            Term::Binder(Binder::Lambda, bindings, x)
        }),
        ("(lambda ((x Int) (y Int)) (+ x y))", {
            let [x, y] = ["x", "y"].map(|s| p.add(Term::new_var(s, int_sort.clone())));
            let inner = p.add(Term::Op(Operator::Add, vec![x, y]));
            let bindings =
                BindingList(vec![("x".into(), int_sort.clone()), ("y".into(), int_sort)]);
            Term::Binder(Binder::Lambda, bindings, inner)
        }),
    ];
    run_parser_tests(&mut p, &cases);
    assert!(matches!(
        parse_term_err("(lambda () false)"),
        Error::Parser(ParserError::EmptySequence, _, _),
    ));
    assert!(matches!(
        parse_term_err("((lambda ((x Int)) (+ x 1)) false)"),
        Error::Parser(ParserError::SortError(_), _, _),
    ));
}

#[test]
fn test_annotated_terms() {
    let mut p = Pool::new();
    let zero = Term::new_int(0);
    let [two, three] = [2, 3].map(|n| p.add(Term::new_int(n)));
    let cases = [
        ("(! 0 :named foo)", zero.clone()),
        ("(! (! 0 :named foo) :named bar)", zero.clone()),
        ("(! 0 :named foo :named bar)", zero.clone()),
        ("(! (! 0 :pattern ((+ 1 0) 3)) :named bar)", zero.clone()),
        ("(ite (! true :named baz) 2 3)", {
            Term::Op(Operator::Ite, vec![p.bool_true(), two, three])
        }),
        ("(! 0 :unknown foo)", zero.clone()),
        ("(! 0 :unknown (list of tokens) :named foo)", zero.clone()),
        ("(! 0 :no :arguments)", zero),
    ];
    run_parser_tests(&mut p, &cases);
    assert!(matches!(
        parse_term_err("(! true)"),
        Error::Parser(ParserError::EmptySequence, _, _),
    ));
    assert!(matches!(
        parse_term_err("(! true not_a_keyword)"),
        Error::Parser(ParserError::UnexpectedToken(_), _, _),
    ));
    assert!(matches!(
        parse_term_err("(! true :named 1 2 3)"),
        Error::Parser(ParserError::UnexpectedToken(_), _, _),
    ));
}

#[test]
fn test_names_and_binders_in_problem() {
    fn parse_problem_err(input: &str) -> Error {
        let mut pool = Pool::new();
        Parser::new(&mut pool, TEST_CONFIG, input.into())
            .and_then(|mut p| p.parse_problem())
            .expect_err("expected error")
    }

    // Expanding a name or a defined function can't capture one of its free variables
    for definition in [
        "(assert (= (! (f x) :named n) 0))",
        "(define-fun n () Int (f x))",
    ] {
        let problem = format!(
            "(declare-fun f (Int) Int)
            (declare-fun x () Int)
            {definition}
            (assert (forall ((x Int)) (= n 0)))"
        );
        assert!(matches!(
            parse_problem_err(&problem),
            Error::Parser(ParserError::CaptureInExpansion(..), _, _),
        ));
    }

    let mut p = Pool::new();

    // Expanding is fine if the definition doesn't mention the bound variable
    let problem = parse_problem(
        &mut p,
        "(declare-fun f (Int) Int)
        (declare-fun x () Int)
        (assert (= (! (f x) :named n) 0))
        (assert (forall ((y Int)) (= n y)))",
    );
    assert_eq!(problem.premises.len(), 2);

    // A bound variable shadows a name
    let problem = parse_problem(
        &mut p,
        "(declare-const a Int)
        (assert (! (> a 0) :named q))
        (assert (exists ((q Bool)) (not q)))",
    );
    let expected = parse_term(&mut p, "(exists ((q Bool)) (not q))");
    assert!(problem.premises.contains(&expected));
}

#[test]
fn test_declare_fun() {
    let mut p = Pool::new();

    parse_terms(
        &mut p,
        "(declare-fun f (Bool Int Real) Real)",
        ["(f false 42 3.14159)"],
    );
    parse_terms(
        &mut p,
        "(declare-fun y () Real)
        (declare-fun f (Real) Int)
        (declare-fun g (Int Int) Bool)",
        ["(g (f y) 0)"],
    );

    let [got] = parse_terms(&mut p, "(declare-fun x () Real)", ["x"]);
    let real_sort = p.add_sort(Sort::Real);
    assert_eq!(p.add(Term::new_var("x", real_sort)), got);
}

#[test]
fn test_declare_sort() {
    let mut p = Pool::new();

    parse_terms(
        &mut p,
        "(declare-sort T 0)
        (declare-sort U 0)
        (declare-sort Y 0)
        (declare-fun t () T)
        (declare-fun u () U)
        (declare-fun f (T U) Y)",
        ["(f t u)"],
    );

    let [got] = parse_terms(
        &mut p,
        "(declare-sort T 0)
        (declare-fun x () T)",
        ["x"],
    );
    let expected_sort = build_sort!(p, (Atom "T"));
    assert_eq!(p.add(Term::new_var("x", expected_sort)), got);
}

#[test]
fn test_define_fun() {
    let mut p = Pool::new();
    let [got] = parse_terms(
        &mut p,
        "(define-fun add ((a Int) (b Int)) Int (+ a b))",
        ["(add 2 3)"],
    );
    assert_eq!(parse_term(&mut p, "(+ 2 3)"), got);

    let [got] = parse_terms(&mut p, "(define-fun x () Int 2)", ["(+ x 3)"]);
    assert_eq!(parse_term(&mut p, "(+ 2 3)"), got);

    let [got] = parse_terms(
        &mut p,
        "(define-fun f ((x Int)) Int (+ x 1))
         (define-fun g ((a Int) (b Int)) Int (* (f a) (f b)))",
        ["(g 2 3)"],
    );
    let expected = parse_term(&mut p, "(* (+ 2 1) (+ 3 1))");
    assert_eq!(expected, got);
}

#[test]
fn test_define_fun_rec() {
    fn run_test(pool: &mut Pool, problem: &str, expected_premises: &[&str]) {
        let mut parser = Parser::new(pool, TEST_CONFIG, problem.into()).expect(ERROR_MESSAGE);
        let got = parser.parse_problem().expect(ERROR_MESSAGE).premises;
        assert_eq!(expected_premises.len(), got.len());
        for &p in expected_premises {
            parser.reset(p.into()).expect(ERROR_MESSAGE);
            let expected = parser.parse_term().expect(ERROR_MESSAGE);
            assert!(got.contains(&expected));
        }
    }
    let mut p = Pool::new();

    run_test(
        &mut p,
        "(define-fun-rec sumr ((x Int)) Int (+ x (ite (> x 0) (sumr (- x 1)) 0)))",
        &["(forall ((x Int))  (= (sumr x) (+ x (ite (> x 0) (sumr (- x 1)) 0))))"],
    );

    run_test(&mut p, "(define-fun-rec five () Int 5)", &["(= five 5)"]);

    run_test(
        &mut p,
        "(define-funs-rec
            ((is-even ((n Int)) Bool) (is-odd ((n Int)) Bool) (zero () Int))
            (
                (ite (= n zero) true (is-odd (- n 1)))
                (ite (= n zero) false (is-even (- n 1)))
                0
            )
        )",
        &[
            "(forall ((n Int)) (= (is-even n) (ite (= n zero) true (is-odd (- n 1)))))",
            "(forall ((n Int)) (= (is-odd n) (ite (= n zero) false (is-even (- n 1)))))",
            "(= zero 0)",
        ],
    );
}

#[test]
fn test_define_sort() {
    let mut p = Pool::new();
    let [got] = parse_terms(
        &mut p,
        "(define-sort booool () Bool)",
        ["(exists ((b booool)) b)"],
    );
    assert_eq!(parse_term(&mut p, "(exists ((b Bool)) b)"), got);

    let [got] = parse_terms(
        &mut p,
        "(define-sort yarrA (Value Key) (Array Key Value))",
        ["(exists ((a (yarrA String Int))) false)"],
    );
    let expected = parse_term(&mut p, "(exists ((a (Array Int String))) false)");
    assert_eq!(expected, got);

    let [got] = parse_terms(
        &mut p,
        "(define-sort vector (T) (Array Int T))
        (define-sort matrix (T) (vector (vector T)))",
        ["(exists ((a (Array String (Array Int (matrix Bool))))) false)"],
    );
    let expected = parse_term(
        &mut p,
        "(exists ((a (Array String (Array Int (Array Int (Array Int Bool)))))) false)",
    );
    assert_eq!(expected, got);
}

#[test]
fn test_assume() {
    let mut p = Pool::new();
    let input = "
        (assume h1 true)
        (assume h2 (or true false) :ignore \"extra\" :attributes)
    ";
    let proof = parse_proof(&mut p, input);
    assert_eq!(proof.commands.len(), 2);

    assert_eq!(
        &proof.commands[0],
        &ProofCommand::Assume {
            id: "h1".into(),
            term: p.bool_true(),
        }
    );

    assert_eq!(
        &proof.commands[1],
        &ProofCommand::Assume {
            id: "h2".into(),
            term: parse_term(&mut p, "(or true false)"),
        }
    );
}

#[test]
fn test_step() {
    let mut p = Pool::new();
    let input = "
        (step t1 (cl (= (+ 2 3) (- 1 2))) :rule rule-name)
        (step t2 (cl) :rule rule-name :premises (t1))
        (step t3 (cl) :rule rule-name :args (1 2.0 \"three\"))
        (step t4 (cl) :rule rule-name :premises (t1 t2 t3) :args (42)
            :ignore_this :and_this (blah blah 0 1))
    ";
    let proof = parse_proof(&mut p, input);
    assert_eq!(proof.commands.len(), 4);

    assert_eq!(
        &proof.commands[0],
        &ProofCommand::Step(ProofStep {
            id: "t1".into(),
            clause: vec![parse_term(&mut p, "(= (+ 2 3) (- 1 2))")],
            rule: "rule-name".into(),
            premises: Vec::new(),
            args: Vec::new(),
        })
    );

    assert_eq!(
        &proof.commands[1],
        &ProofCommand::Step(ProofStep {
            id: "t2".into(),
            clause: Vec::new(),
            rule: "rule-name".into(),
            premises: vec![(0, 0)],
            args: Vec::new(),
        })
    );

    assert_eq!(
        &proof.commands[2],
        &ProofCommand::Step(ProofStep {
            id: "t3".into(),
            clause: Vec::new(),
            rule: "rule-name".into(),
            premises: Vec::new(),
            args: {
                vec![
                    Term::new_int(1),
                    Term::new_real(2),
                    Term::new_string("three"),
                ]
                .into_iter()
                .map(|term| p.add(term))
                .collect()
            },
        })
    );

    assert_eq!(
        &proof.commands[3],
        &ProofCommand::Step(ProofStep {
            id: "t4".into(),
            clause: Vec::new(),
            rule: "rule-name".into(),
            premises: vec![(0, 0), (0, 1), (0, 2)],
            args: vec![p.add(Term::new_int(42))],
        })
    );
}

#[test]
fn test_premises_in_subproofs() {
    let mut p = Pool::new();
    let input = "
        (assume h1 true)
        (assume h2 true)
        (anchor :step t3)
        (step t3.t1 (cl) :rule rule-name :premises (h1 h2))
        (step t3.t2 (cl) :rule rule-name :premises (t3.t1 h1 h2))
        (step t3 (cl) :rule rule-name :premises (h2 h1))
    ";
    let proof = parse_proof(&mut p, input);
    assert_eq!(proof.commands.len(), 3);
    let subproof = match &proof.commands[2] {
        ProofCommand::Subproof(s) => &s.commands,
        _ => panic!(),
    };
    assert_eq!(subproof.len(), 3);
    assert_eq!(
        &subproof[0],
        &ProofCommand::Step(ProofStep {
            id: "t3.t1".into(),
            clause: Vec::new(),
            rule: "rule-name".into(),
            premises: vec![(0, 0), (0, 1)],
            args: Vec::new(),
        })
    );
    assert_eq!(
        &subproof[1],
        &ProofCommand::Step(ProofStep {
            id: "t3.t2".into(),
            clause: Vec::new(),
            rule: "rule-name".into(),
            premises: vec![(1, 0), (0, 0), (0, 1)],
            args: Vec::new(),
        })
    );
    assert_eq!(
        &subproof[2],
        &ProofCommand::Step(ProofStep {
            id: "t3".into(),
            clause: Vec::new(),
            rule: "rule-name".into(),
            premises: vec![(0, 1), (0, 0)],
            args: Vec::new(),
        })
    );

    // The step that ends a subproof can't use the commands inside that same subproof as premises
    let bad_inputs = [
        "(anchor :step t1)
        (step t1.t1 (cl) :rule rule-name)
        (step t1 (cl) :rule rule-name :premises (t1.t1))",
        "(anchor :step t1)
        (assume t1.h1 true)
        (step t1.t1 (cl) :rule rule-name)
        (step t1 (cl) :rule rule-name :premises (t1.h1))",
        "(anchor :step t1)
        (anchor :step t1.t1)
        (step t1.t1.t1 (cl) :rule rule-name)
        (step t1.t1 (cl) :rule rule-name)
        (step t1 (cl) :rule rule-name :premises (t1.t1))",
    ];
    for input in bad_inputs {
        assert!(matches!(
            parse_proof_err(&mut p, input),
            Error::Parser(ParserError::PremiseInsideClosedSubproof(_), _, _)
        ));
    }
}

#[test]
fn test_repeated_step_ids() {
    let mut p = Pool::new();
    let cases = [
        // In the same scope
        "(assume h1 true) (step h1 (cl) :rule hole)",
        // An id from an enclosing subproof
        "(assume h1 true)
        (anchor :step t2)
        (step h1 (cl) :rule hole)
        (step t2 (cl) :rule hole)",
        // An id from a sibling subproof, which is not visible anymore
        "(anchor :step t1)
        (step s (cl) :rule hole)
        (step t1 (cl) :rule hole)
        (anchor :step t2)
        (step s (cl) :rule hole)
        (step t2 (cl) :rule hole)",
        "(anchor :step t1)
        (assume a0 true)
        (step t1.t1 (cl) :rule hole)
        (step t1 (cl) :rule hole)
        (anchor :step t2)
        (assume a0 true)
        (step t2.t1 (cl) :rule hole)
        (step t2 (cl) :rule hole)",
        // An id from a subproof that was already closed
        "(anchor :step t1)
        (step s (cl) :rule hole)
        (step t1 (cl) :rule hole)
        (step s (cl) :rule hole)",
    ];
    for input in cases {
        assert!(matches!(
            parse_proof_err(&mut p, input),
            Error::Parser(ParserError::RepeatedStepId(_), _, _),
        ));
    }
}

#[test]
fn test_assumes_after_steps_in_subproofs() {
    let mut p = Pool::new();
    let bad_input = "
        (assume h1 true)
        (assume h2 true)
        (anchor :step t3)
        (step t3.t1 (cl) :rule rule-name :premises (h1 h2))
        (assume h3 false)
        (step t3.t2 (cl) :rule rule-name :premises (t3.t1 h1 h2))
        (step t3 (cl) :rule rule-name :premises (h1 t3.t1 h2 t3.t2))
    ";

    assert!(matches!(
        parse_proof_err(&mut p, bad_input),
        Error::Parser(ParserError::AssumeAfterStepInSubproof(_), _, _)
    ));
}

#[test]
fn test_bitvectors() {
    let mut p = Pool::new();
    let cases = [
        (
            "(assume a0 (not (bvuge (bvcomp (_ bv1 4) (_ bv1 4)) (_ bv1 1))))",
            ProofCommand::Assume {
                id: "a0".into(),
                term: parse_term(
                    &mut p,
                    "(not (bvuge (bvcomp (_ bv1 4) (_ bv1 4)) (_ bv1 1)))",
                ),
            },
        ),
        (
            "(assume a0 (not (bvuge (bvcomp #b0000 #b0000) #b1)))",
            ProofCommand::Assume {
                id: "a0".into(),
                term: parse_term(&mut p, "(not (bvuge (bvcomp #b0000 #b0000) #b1)))"),
            },
        ),
    ];

    for (input, expected_value) in cases {
        let proof = parse_proof(&mut p, input);
        assert_eq!(proof.commands.len(), 1);
        assert_eq!(&proof.commands[0], &expected_value);
    }

    assert!(matches!(
        parse_term_err("(_ bv 4)"),
        Error::Parser(ParserError::WrongNumberOfArgs(_, 1), _, _),
    ));
    assert!(matches!(
        parse_term_err("(_ bvfoo 4)"),
        Error::Parser(ParserError::InvalidIndexedOp(_), _, _),
    ));
    assert!(matches!(
        parse_term_err("(_ bv5 0)"),
        Error::Parser(ParserError::WrongValueOfArgs(_, _), _, _),
    ));
    assert!(matches!(
        parse_term_err("(_ bv5 99999999999999999999999)"),
        Error::Parser(ParserError::WrongValueOfArgs(_, _), _, _),
    ));
    assert!(matches!(
        parse_term_err("((as const (Array Int (_ BitVec 99999999999999999999999))) #b0)"),
        Error::Parser(ParserError::WrongValueOfArgs(_, _), _, _),
    ));
}

#[test]
fn test_indexed_operators() {
    let mut p = Pool::new();
    let cases = [
        (
            "(assume a0 (= ((_ zero_extend 2) #b100) #b00100))",
            ProofCommand::Assume {
                id: "a0".into(),
                term: parse_term(&mut p, "(= ((_ zero_extend 2) #b100) #b00100)"),
            },
        ),
        (
            "(assume a0 (= ((_ sign_extend 2) #b100) #b00100))",
            ProofCommand::Assume {
                id: "a0".into(),
                term: parse_term(&mut p, "(= ((_ sign_extend 2) #b100) #b00100)"),
            },
        ),
        (
            "(assume a0 (= ((_ zero_extend 2) (_ bv1 4)) (_ bv1 6)))",
            ProofCommand::Assume {
                id: "a0".into(),
                term: parse_term(&mut p, "(= ((_ zero_extend 2) (_ bv1 4)) (_ bv1 6))"),
            },
        ),
    ];

    for (input, expected_value) in cases {
        let proof = parse_proof(&mut p, input);
        assert_eq!(proof.commands.len(), 1);
        assert_eq!(&proof.commands[0], &expected_value);
    }

    let config = TEST_CONFIG.allow_higher_order_indexed_ops(true);
    assert!(matches!(
        parse_term_err_with_config(config, "(extract 3)"),
        Error::Parser(ParserError::WrongNumberOfArgs(_, 1), _, _),
    ));
    assert!(matches!(
        parse_term_err_with_config(config, "(bv (+ 1 2) 4)"),
        Error::Parser(ParserError::ExpectedIntegerConstant(_), _, _),
    ));

    let term = parse_term(&mut p, "((_ tuple.select 1) (tuple 1 true))");
    assert_eq!(*p.sort(&term), Sort::Bool);
}

#[test]
fn test_symbol_shadowing() {
    let mut p = Pool::new();

    // Declared symbols shadow built-in operators
    let definitions = "
        (declare-const abs Int)
        (declare-const int.pow2 Int)
        (declare-const tuple Int)
        (declare-const and Int)
        (declare-const re.none Int)
    ";
    let terms = ["abs", "int.pow2", "tuple", "and", "re.none"];
    let parsed = parse_terms(&mut p, definitions, terms);
    for (term, name) in parsed.iter().zip(["abs", "int.pow2", "tuple", "and"]) {
        assert_eq!(term.as_var(), Some(name));
    }

    // So do bound variables
    let [term] = parse_terms(&mut p, "", ["(forall ((abs Bool)) abs)"]);
    let (_, _, inner) = term.as_binder().unwrap();
    assert_eq!(inner.as_var(), Some("abs"));

    // Function definitions shadow declarations
    let definitions = "(declare-const k Int) (define-fun k () Int 5)";
    let [k] = parse_terms(&mut p, definitions, ["k"]);
    assert_eq!(*k, Term::new_int(5));

    // Symbols declared in the problem are not in scope in Rare rules
    let input = Input {
        problem: "(declare-const abs Int)".into(),
        proof: "".into(),
        rare_rules: Some(
            "(declare-rare-rule abs-abs ((x Int)) :args (x) :conclusion (= (abs (abs x)) (abs x)))"
                .into(),
        ),
    };
    let _ = parse_with_pool(input, TEST_CONFIG, &mut p).unwrap();
}

#[test]
fn test_builtin_sort_names() {
    let mut p = Pool::new();
    for input in [
        "(declare-sort Bool 0)",
        "(declare-sort BitVec 0)",
        "(define-sort Int () Bool)",
        "(declare-datatype Real ((A) (B)))",
        "(declare-datatypes ((String 0)) (((A) (B))))",
    ] {
        let err = Parser::new(&mut p, TEST_CONFIG, input.into())
            .and_then(|mut parser| parser.parse_problem())
            .expect_err("expected error");
        assert!(matches!(
            err,
            Error::Parser(ParserError::RedeclaredBuiltinSort(_), _, _)
        ));
    }
}

#[test]
fn test_bv_widths() {
    let mut p = Pool::new();

    // Widths up to `u32::MAX` are accepted
    let term = parse_term(&mut p, "((_ zero_extend 4294967293) #b11)");
    assert_eq!(*p.sort(&term), Sort::BitVec(u32::MAX));

    // Width arguments must be between 1 and `u32::MAX`
    for input in [
        "(_ bv0 4294967296)",
        "(@bv 0 0)",
        "(@bv 0 4294967296)",
        "((_ int_to_bv 0) 5)",
        "((_ int_to_bv (- 1)) 5)",
        "((_ int_to_bv 4294967296) 5)",
        "((as const (Array Int (_ BitVec 0))) #b0)",
        "((as const (Array Int (_ BitVec 4294967296))) #b0)",
    ] {
        assert!(
            matches!(
                parse_term_err(input),
                Error::Parser(ParserError::WrongValueOfArgs(_, _), _, _),
            ),
            "{input}"
        );
    }

    // So must the width of the result of an operator
    for input in [
        "((_ zero_extend 4294967294) #b11)",
        "((_ zero_extend 18446744073709551615) #b11)",
        "((_ sign_extend 4294967294) #b11)",
        "((_ repeat 0) #b11)",
        "((_ repeat 2147483648) #b11)",
        "(concat ((_ zero_extend 4294967293) #b11) #b1)",
    ] {
        assert!(
            matches!(
                parse_term_err(input),
                Error::Parser(ParserError::InvalidBvWidth(_), _, _),
            ),
            "{input}"
        );
    }
}

#[test]
fn test_qualified_operators() {
    let mut p = Pool::new();
    let cases = [("((as const (Array Int Real)) 0.0)", {
        let sort = build_sort!(p, (Array Int Real));
        Term::AsOp(
            QualifiedOperator::Const,
            sort,
            vec![p.add(Term::new_real(0))],
        )
    })];
    run_parser_tests(&mut p, &cases);

    assert!(matches!(
        parse_term_err("((as const Real) 0.0)"),
        Error::Parser(ParserError::SortError(_), _, _),
    ));
    assert!(matches!(
        parse_term_err("((as undefined (Array Int Int)) 1)"),
        Error::Parser(ParserError::UndefinedIden(_), _, _),
    ));
}

#[test]
fn test_custom_operators() {
    let mut p = Pool::new();
    let term = parse_term(&mut p, "(str.rev \"abc\")");
    assert_eq!(p.sort(&term).as_ref(), &Sort::String);

    let term = parse_term(&mut p, "(str.to_lower \"abc\")");
    assert_eq!(p.sort(&term).as_ref(), &Sort::String);

    let term = parse_term(&mut p, "(str.to_upper \"abc\")");
    assert_eq!(p.sort(&term).as_ref(), &Sort::String);

    let term = parse_term(&mut p, "(str.update \"abc\" 1 \"x\")");
    assert_eq!(p.sort(&term).as_ref(), &Sort::String);

    assert!(matches!(
        parse_term_err("(str.rev 1)"),
        Error::Parser(ParserError::SortError(_), _, _),
    ));
    assert!(matches!(
        parse_term_err("(str.update \"abc\" \"1\" \"x\")"),
        Error::Parser(ParserError::SortError(_), _, _),
    ));
    assert!(matches!(
        parse_term_err("(str.update \"abc\" 1)"),
        Error::Parser(ParserError::WrongNumberOfArgs(_, _), _, _),
    ));

    let term = parse_term(&mut p, "(int.pow2 3)");
    assert_eq!(p.sort(&term).as_ref(), &Sort::Int);

    let term = parse_term(&mut p, "(int.ispow2 3)");
    assert_eq!(p.sort(&term).as_ref(), &Sort::Bool);

    let term = parse_term(&mut p, "(sin real.pi)");
    assert_eq!(p.sort(&term).as_ref(), &Sort::Real);

    let term = parse_term(&mut p, "(str.indexof_re \"abc\" re.all 0)");
    assert_eq!(p.sort(&term).as_ref(), &Sort::Int);

    assert!(matches!(
        parse_term_err("(sin 1)"),
        Error::Parser(ParserError::SortError(_), _, _),
    ));
}

#[test]
fn test_parametric_custom_operators() {
    let mut p = Pool::new();
    let [int, string] = [Sort::Int, Sort::String].map(|s| p.add_sort(s));

    let term = parse_term(
        &mut p,
        "(set.union (set.singleton \"a\") (set.singleton \"b\"))",
    );
    assert_eq!(p.sort(&term).as_ref(), &Sort::Set(string));

    let term = parse_term(&mut p, "(set.member 1 (set.singleton 2))");
    assert_eq!(p.sort(&term).as_ref(), &Sort::Bool);

    let term = parse_term(&mut p, "(set.card (set.singleton 1))");
    assert_eq!(p.sort(&term).as_ref(), &Sort::Int);

    let term = parse_term(&mut p, "(rel.tclosure (set.singleton (tuple 1 2)))");
    let pair = p.add_sort(Sort::Tuple(vec![int.clone(), int]));
    assert_eq!(p.sort(&term).as_ref(), &Sort::Set(pair));

    let term = parse_term(&mut p, "tuple.unit");
    assert_eq!(p.sort(&term).as_ref(), &Sort::Tuple(Vec::new()));

    assert!(matches!(
        parse_term_err("(set.member 1 (set.singleton \"a\"))"),
        Error::Parser(ParserError::SortError(_), _, _),
    ));
    assert!(matches!(
        parse_term_err("(set.card 1)"),
        Error::Parser(ParserError::SortError(_), _, _),
    ));
    assert!(matches!(
        parse_term_err("(rel.tclosure (set.singleton (tuple 1 \"a\")))"),
        Error::Parser(ParserError::SortError(_), _, _),
    ));
    assert!(matches!(
        parse_term_err("(rel.tclosure (set.singleton (tuple 1 2 3)))"),
        Error::Parser(ParserError::SortError(_), _, _),
    ));

    // Like in RARE rules, terms whose sort is a sort variable are accepted
    let [member, card] = parse_terms(
        &mut p,
        "(declare-const @T0 Type) (declare-const x @T0)",
        ["(set.member x (set.singleton 1))", "(set.card x)"],
    );
    assert_eq!(p.sort(&member).as_ref(), &Sort::Bool);
    assert_eq!(p.sort(&card).as_ref(), &Sort::Int);
}

#[test]
fn test_proofs_with_extra_parens() {
    let mut p = Pool::new();
    let proof = parse_proof(&mut p, "( (assume h1 true) )");
    assert_eq!(proof.commands.len(), 1);
    assert_eq!(
        &proof.commands[0],
        &ProofCommand::Assume {
            id: "h1".into(),
            term: p.bool_true(),
        }
    );

    // Empty proof with extra parens
    let proof = parse_proof(&mut p, "()");
    assert_eq!(proof.commands.len(), 0);

    // Extra set of parens
    assert!(matches!(
        parse_proof_err(&mut p, "(( (assume h1 true) ))"),
        Error::Parser(ParserError::UnexpectedToken(t), _, _) if t == "("
    ));

    // Stuff after final closing parens
    assert!(matches!(
        parse_proof_err(&mut p, "( (assume h1 true) ) (assume h2 false)"),
        Error::Parser(ParserError::UnexpectedToken(t), _, _) if t == "("
    ));

    // Missing closing parens
    assert!(matches!(
        parse_proof_err(&mut p, "( (assume h1 true)"),
        Error::Parser(ParserError::UnexpectedToken(t), _, _) if t == "EOF"
    ));

    // Missing opening parens
    assert!(matches!(
        parse_proof_err(&mut p, "(assume h1 true) )"),
        Error::Parser(ParserError::UnexpectedToken(t), _, _) if t == ")"
    ));
}

#[test]
fn test_datatypes() {
    let mut p = Pool::new();
    // Basic
    parse_problem(
        &mut p,
        "(declare-datatype Color ((red) (green) (blue)))

        ; sort symbol
        (declare-const c Color)

        (assert (= c green))
        (assert (= c blue))

        ; testers
        (assert ((_ is red) red))
        (assert ((_ is blue) c))

        ; matching on color
        (define-fun redness ((c Color)) Int
            (match c (
                (red 100)
                (other 0)
            ))
        )",
    );

    // Parametric datatypes
    parse_problem(
        &mut p,
        "(declare-datatype Option (par (X) ((none) (some (val X)))))
        (declare-const o (Option Int))

        (assert (= (val (some 10)) 10))
        (assert ((_ is some) (some 10)))
        (assert (not ((_ is some) none)))
        (assert (not (= (some 1) none)))

        (declare-datatype Pair (par (X Y) ((pair (first X) (second Y)))))
        (declare-const p (Pair Int Bool))

        (assert (= (first (pair 3 true)) 3))
        (assert (= (second (pair 3 true)) true))",
    );

    // Recursive datatypes
    parse_problem(
        &mut p,
        "(declare-datatype List (par (T) (
            (nil)
            (cons (head T) (tail (List T)))
        )))
        (declare-const b (List Bool))

        (assert (= b nil))
        (assert (= b (cons true nil)))

        (define-fun is-empty ((l (List Int))) Bool
            (match l (
                (nil true)
                ((cons h t) false)
            ))
        )

        (declare-datatypes ((Tree 1) (TreeList 1)) (
            (par (X) (
                (node (value X) (children (TreeList X)))
            ))
            (par (Y) (
                (empty)
                (insert (head (Tree Y)) (tail (TreeList Y)))
            ))
        ))",
    );
}
