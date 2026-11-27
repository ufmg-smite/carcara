//! This module contains rules that are not yet in the specification for the Alethe format.

// TODO: 10 of these rules are now in the spec, and should be moved (`reordering`, `shuffle`,
// `symm`, `not_symm`, `eq_symmetric`, `weakening`, `and_intro`, `bind_let`, `la_mult_pos`,
// `la_mult_neg`)

use super::{
    CheckerError, EqualityError, RuleArgs, RuleResult, assert_clause_len, assert_eq,
    assert_num_premises, get_premise_term,
};
use crate::{
    ast::*,
    checker::{
        error::{err, rassert},
        rules::{assert_operation_len, subproof::check_renaming_anchor},
    },
    utils::{MultiSet, MultiSetDifference},
};
use std::collections::HashMap;

pub fn reordering(RuleArgs { conclusion, premises, .. }: RuleArgs) -> RuleResult {
    assert_num_premises(premises, 1)?;

    let premise = premises[0].clause;
    assert_clause_len(conclusion, premise.len())?;

    let premise_set: MultiSet<_> = premise.iter().collect();
    let conclusion_set: MultiSet<_> = conclusion.iter().collect();
    match conclusion_set.symmetric_difference(&premise_set) {
        MultiSetDifference::None => Ok(()),
        MultiSetDifference::Missing(t) => Err(CheckerError::MissingTermInClause((*t).clone())),
        MultiSetDifference::Extra(t) => Err(CheckerError::ExtraTermInClause((*t).clone())),
    }
}

pub fn shuffle(RuleArgs { conclusion, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (left, right) = match_term_err!((= l r) = &conclusion[0])?;
    let (left_args, right_args) = {
        let ((l_op, l), (r_op, r)) = (left.as_op_err()?, right.as_op_err()?);
        assert_eq(&l_op, &r_op)?;
        match l_op {
            Operator::Add | Operator::Mult | Operator::And | Operator::Or => (l, r),
            other => return err!("operator '{other}' is not commutative"),
        }
    };

    let left_multiset: MultiSet<_> = left_args.iter().collect();
    let right_multiset: MultiSet<_> = right_args.iter().collect();
    if left_multiset != right_multiset {
        return Err(CheckerError::CommutativeArgsNotEqual(
            left.clone(),
            right.clone(),
        ));
    }
    Ok(())
}

pub fn symm(RuleArgs { conclusion, premises, .. }: RuleArgs) -> RuleResult {
    assert_num_premises(premises, 1)?;
    assert_clause_len(conclusion, 1)?;

    let premise = get_premise_term(&premises[0])?;
    let (p_1, q_1) = match_term_err!((= p q) = premise)?;
    let (q_2, p_2) = match_term_err!((= q p) = &conclusion[0])?;
    assert_eq(p_1, p_2)?;
    assert_eq(q_1, q_2)
}

pub fn not_symm(RuleArgs { conclusion, premises, .. }: RuleArgs) -> RuleResult {
    assert_num_premises(premises, 1)?;
    assert_clause_len(conclusion, 1)?;

    let premise = get_premise_term(&premises[0])?;
    let (p_1, q_1) = match_term_err!((not (= p q)) = premise)?;
    let (q_2, p_2) = match_term_err!((not (= q p)) = &conclusion[0])?;
    assert_eq(p_1, p_2)?;
    assert_eq(q_1, q_2)
}

pub fn eq_symmetric(RuleArgs { conclusion, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    match_term_err!((= (= t u) (= u t)) = &conclusion[0])?;
    Ok(())
}

pub fn eq_mp(RuleArgs { conclusion, premises, .. }: RuleArgs) -> RuleResult {
    assert_num_premises(premises, 2)?;
    assert_clause_len(conclusion, 1)?;

    let phi_1 = get_premise_term(&premises[0])?;
    let equivalence = get_premise_term(&premises[1])?;
    let (left, right) = match_term_err!((= phi_1 phi_2) = equivalence)?;

    assert_eq(left, phi_1)?;
    assert_eq(right, &conclusion[0])
}

pub fn weakening(RuleArgs { conclusion, premises, .. }: RuleArgs) -> RuleResult {
    assert_num_premises(premises, 1)?;
    let premise = premises[0].clause;
    assert_clause_len(conclusion, premise.len()..)?;
    for (t, u) in premise.iter().zip(conclusion) {
        assert_eq(t, u)?;
    }
    Ok(())
}

pub fn and_intro(RuleArgs { conclusion, premises, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let and_contents = match_term_err!((and ...) = &conclusion[0])?;
    assert_num_premises(premises, and_contents.len())?;

    // for the rule to be correct, each element of `and_contents` must
    // be the conclusion of a premise, in the right order. If a
    // premise has a non-unit conclusion, it must correspond to an OR
    // term in `and_contents`
    for i in 0..and_contents.len() {
        let and_arg = &and_contents[i];
        match premises[i].clause {
            [term] => {
                assert_eq(and_arg, term)?;
            }
            _ => {
                let premise_as_or = pool.add(Term::Op(Operator::Or, premises[i].clause.to_vec()));
                assert_eq(and_arg, &premise_as_or)?;
            }
        };
    }
    Ok(())
}

pub fn bind_let(
    RuleArgs {
        conclusion,
        premises,
        pool,
        context,
        previous_command,
        ..
    }: RuleArgs,
) -> RuleResult {
    let previous_command = previous_command.ok_or(CheckerError::MustBeLastStepInSubproof)?;

    assert_clause_len(conclusion, 1)?;

    let (phi, phi_prime) = match_term_err!((= p q) = get_premise_term(&previous_command)?)?;

    let (left, right) = match_term_err!((= l r) = &conclusion[0])?;

    let (l_bindings, left) = left.as_let_err()?;
    let (r_bindings, right) = right.as_let_err()?;

    if l_bindings.len() != r_bindings.len() {
        return Err(EqualityError::ExpectedEqual(l_bindings.clone(), r_bindings.clone()).into());
    }

    let mut premises_iter = premises
        .iter()
        .map(|p| match_term_err!((= t u) = get_premise_term(p)?))
        .collect::<Result<Vec<_>, _>>()?
        .into_iter();
    for (left, right) in l_bindings.iter().zip(r_bindings) {
        if left.0 != right.0 {
            return Err(
                EqualityError::ExpectedEqual(l_bindings.clone(), r_bindings.clone()).into(),
            );
        }

        // This will consume premises until it finds one that justifies the needed equality, so
        // unnecessary premises are just ignored
        if left.1 != right.1 && !premises_iter.any(|p| p == (&left.1, &right.1)) {
            return Err(EqualityError::ExpectedEqual(left.1.clone(), right.1.clone()).into());
        }
    }

    assert_eq(left, phi)?;
    assert_eq(right, phi_prime)?;

    // The anchor must fix the variables bound by the `let` terms, and can't change any other
    // variable
    let [xs, ys] = [l_bindings, r_bindings].map(|b| {
        b.iter()
            .map(|(name, value)| {
                let sort = pool.sort(value);
                pool.add(Term::new_var(name, sort))
            })
            .collect::<Vec<_>>()
    });
    let args = &context.last().unwrap().args;
    check_renaming_anchor(pool, args, &xs, &ys)
}

pub fn la_mult_pos(args: RuleArgs) -> RuleResult {
    la_mult_generic(args.conclusion, true)
}

pub fn la_mult_neg(args: RuleArgs) -> RuleResult {
    la_mult_generic(args.conclusion, false)
}

fn la_mult_generic(conclusion: &[Rc<Term>], is_pos: bool) -> RuleResult {
    use rug::Rational;

    fn match_comparison_term(
        op: Operator,
        term: &Rc<Term>,
    ) -> Result<(&Rc<Term>, &Rc<Term>), CheckerError> {
        match op {
            Operator::Equals => match_term_err!((= a b) = term),
            Operator::LessThan => match_term_err!((< a b) = term),
            Operator::GreaterThan => match_term_err!((> a b) = term),
            Operator::LessEq => match_term_err!((<= a b) = term),
            Operator::GreaterEq => match_term_err!((>= a b) = term),
            _ => Err(CheckerError::InvalidComparisonOperator(op)),
        }
    }

    assert_clause_len(conclusion, 1)?;
    let (m_comparison, original, scaled) =
        match_term_err!((=> (and m_comparison original) scaled) = &conclusion[0])?;
    let (m, zero) = if is_pos {
        match_term_err!((> m zero) = m_comparison)
    } else {
        match_term_err!((< m zero) = m_comparison)
    }?;
    rassert!(
        zero.as_number_err()? == 0,
        CheckerError::ExpectedNumber(Rational::new(), zero.clone())
    );

    let (op, args) = original.as_op_err()?;
    assert_operation_len(op, args, 2)?;
    let (l, r) = (&args[0], &args[1]);

    let op = if is_pos {
        op
    } else {
        match op {
            Operator::Equals => Operator::Equals,
            Operator::LessThan => Operator::GreaterThan,
            Operator::GreaterThan => Operator::LessThan,
            Operator::LessEq => Operator::GreaterEq,
            Operator::GreaterEq => Operator::LessEq,
            _ => return Err(CheckerError::InvalidComparisonOperator(op)),
        }
    };

    let (ml, mr) = match_comparison_term(op, scaled)?;
    let ((m_1, l_1), (m_2, r_2)) = (
        match_term_err!((* m l) = ml)?,
        match_term_err!((* m r) = mr)?,
    );
    assert_eq(m, m_1)?;
    assert_eq(m, m_2)?;

    assert_eq(l, l_1)?;
    assert_eq(r, r_2)
}

pub fn la_mult_sign(RuleArgs { conclusion, .. }: RuleArgs) -> RuleResult {
    #[derive(Clone, Copy, PartialEq)]
    enum Comparison {
        Less,
        Greater,
        NotEq,
    }

    assert_clause_len(conclusion, 1)?;
    let (comparisons, right) = match_term_err!((=> left right) = &conclusion[0])?;
    let comparisons = match comparisons.as_ref() {
        Term::Op(Operator::And, args) => args.as_slice(),
        _ => std::slice::from_ref(comparisons),
    };
    let map: HashMap<_, _> = comparisons
        .iter()
        .map(|comp| {
            if let Some(var) = match_term!((< var 0) = comp) {
                Ok((var, Comparison::Less))
            } else if let Some(var) = match_term!((> var 0) = comp) {
                Ok((var, Comparison::Greater))
            } else if let Some(var) = match_term!((not (= var 0)) = comp) {
                Ok((var, Comparison::NotEq))
            } else {
                Err(CheckerError::ExpectedComparisonOp(comp.clone()))
            }
        })
        .collect::<Result<_, _>>()?;

    let (monomial, monomial_comp) = {
        if let Some(var) = match_term!((< mono 0) = right) {
            (var, Comparison::Less)
        } else if let Some(var) = match_term!((> mono 0) = right) {
            (var, Comparison::Greater)
        } else {
            return Err(CheckerError::ExpectedComparisonOp(right.clone()));
        }
    };
    let monomial = match monomial.as_ref() {
        Term::Op(Operator::Mult, args) => args.as_slice(),
        _ => std::slice::from_ref(monomial),
    };
    let multiset: MultiSet<_> = monomial.iter().collect();

    // We iterate directly on the underlying hashmap of the multiset (`.0`), so we can get at the
    // (term, quantity) pairs.
    let got = multiset
        .0
        .into_iter()
        .map(|(var, quantity)| {
            let Some(comp) = map.get(var) else {
                return err!("missing comparison for monomial variable '{var}'");
            };
            // The contribution for this variable will always be `>` if its power is even
            if quantity % 2 == 0 {
                Ok(Comparison::Greater)
            } else {
                Ok(*comp)
            }
        })
        .reduce(|a, b| match (a?, b?) {
            // negative * negative = positive
            (Comparison::Less, Comparison::Less) => Ok(Comparison::Greater),

            // positive * whatever = whatever
            (Comparison::Greater, other) | (other, Comparison::Greater) => Ok(other),

            // otherwise we don't know the sign
            (Comparison::NotEq, _) | (_, Comparison::NotEq) => Ok(Comparison::NotEq),
        })
        .unwrap()?;

    if got == monomial_comp {
        Ok(())
    } else {
        err!("monomial relation does not match expected, got: '{right}'")
    }
}

pub fn la_mult_abs_comparison(RuleArgs { conclusion, premises, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (root_op, t, s) =
        if let Some((t, s)) = match_term!((= (abs (* ...)) (abs (* ...))) = &conclusion[0]) {
            (Operator::Equals, t, s)
        } else {
            let (t, s) = match_term_err!((> (abs (* ...)) (abs (* ...))) = &conclusion[0])?;
            (Operator::GreaterThan, t, s)
        };

    if t.len() != s.len() {
        return Err(CheckerError::WrongNumberOfTermsInOp(
            Operator::Mult,
            t.len().into(),
            s.len(),
        ));
    }
    assert_num_premises(premises, t.len())?;

    for (i, (premise, (ti, si))) in premises.iter().zip(t.iter().zip(s)).enumerate() {
        let premise = get_premise_term(premise)?;
        let (prem_ti, prem_si) = if root_op == Operator::Equals {
            match_term_err!((= (abs ti) (abs si)) = premise)?
        } else if i == 0 {
            // If the root operator is `>`, The first premise must have the `>` form
            match_term_err!((> (abs ti) (abs si)) = premise)?
        } else if let Some((prem_ti, prem_si)) =
            match_term!((and (= (abs ti) (abs si)) (not (= ti 0))) = premise)
        {
            // ...but all others can optionally have this different form
            (prem_ti, prem_si)
        } else {
            match_term_err!((> (abs ti) (abs si)) = premise)?
        };

        assert_eq(ti, prem_ti)?;
        assert_eq(si, prem_si)?;
    }

    Ok(())
}

pub fn mod_simplify(RuleArgs { conclusion, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (left, right) = match_term_err!((= l r) = &conclusion[0])?;
    let (t1, t2) = match_term_err!((mod t1 t2) = left)?;

    let [a, b] = [t1, t2].map(|term| {
        let value = term.as_signed_number_err()?;
        if !value.is_integer() {
            return Err(CheckerError::ExpectedAnyInteger(term.clone()));
        }
        Ok(value.into_numer_denom().0)
    });
    // I wouldn't need to do this if `array_try_map` was stable:
    // https://github.com/rust-lang/rust/issues/79711
    let [a, b] = [a?, b?];

    let result = right.as_signed_number_err()?;

    if b.is_zero() {
        return Err(CheckerError::DivOrModByZero);
    }

    let expected = a.modulo(&b);
    rassert!(
        result == expected,
        CheckerError::ExpectedNumber(expected.into(), right.clone())
    );
    Ok(())
}

pub fn evaluate(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (term, value) = match_term_err!((= term value) = &conclusion[0])?;
    assert_eq(&term.evaluate(pool), value)
}

pub fn beta_equiv(RuleArgs { conclusion, pool, polyeq_time, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (left, right) = match_term_err!((= left right) = &conclusion[0])?;

    let Term::App(lambda, args) = left.as_ref() else {
        return Err(CheckerError::TermOfWrongForm(
            "((lambda ... body) args)",
            left.clone(),
        ));
    };
    let (left_bindings, left_inner) = match_term_err!((lambda ... body) = lambda)?;

    let remaining_bindings = &left_bindings[args.len()..];

    // To correctly deal with application capturing a remaining argument , we apply the substitution
    // to the entire lambda term, not just the body, which allows the substitution to detect if a
    // binding needs renaming. For example, in the term ((λx, y. x + y) y), the y binding needs to
    // be renamed.
    let left = if !remaining_bindings.is_empty() {
        &pool.add(Term::Binder(
            Binder::Lambda,
            BindingList(remaining_bindings.to_vec()),
            left_inner.clone(),
        ))
    } else {
        left_inner
    };

    let substitution = left_bindings
        .iter()
        .zip(args)
        .map(|(var, value)| (pool.add(var.clone().into()), value.clone()))
        .collect();

    let reduced = Substitution::new(pool, substitution)?.apply(pool, left);

    // The reduced term must be the same as the right-hand side, up to renaming of bound variables.
    // Unlike `alpha_equiv`, we don't allow reordering of equalities
    if !Polyeq::new()
        .alpha_equiv(true)
        .eq_with_time(&reduced, right, polyeq_time)
    {
        return Err(EqualityError::ExpectedEqual(reduced, right.clone()).into());
    }
    Ok(())
}

pub fn div_intro(RuleArgs { conclusion, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;

    let (b, _, c) =
        match_term_err!((and (<= (* b (div a b)) a) (< a (* b (+ (div a b) c)))) = &conclusion[0])?;

    let b = b.as_signed_number_err()?;
    if b.is_zero() {
        return Err(CheckerError::DivOrModByZero);
    }
    let expected = if b.is_positive() { 1 } else { -1 };
    if c.as_signed_number_err()? != expected {
        return Err(CheckerError::ExpectedNumber(expected.into(), c.clone()));
    }

    Ok(())
}

pub fn log2_intro(RuleArgs { conclusion, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    match_term_err!(
        (and
            (=> (< 0 x) (and (<= (int_pow2 (int_log2 x)) x) (< x (int_pow2 (+ (int_log2 x) 1)))))
            (=> (not (< 0 x)) (= (int_log2 x) 0))
        ) = &conclusion[0]
    )?;
    Ok(())
}

pub fn to_int_intro(RuleArgs { conclusion, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    match_term_err!(
        (and (<= 0 (- x (to_real (to_int x)))) (< (- x (to_real (to_int x))) 1))
        = &conclusion[0]
    )?;
    Ok(())
}
