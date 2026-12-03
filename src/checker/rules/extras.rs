//! This module contains rules that are not yet in the specification for the Alethe format.

use super::{
    CheckerError, EqualityError, RuleArgs, RuleResult, assert_clause_len, assert_eq,
    assert_num_premises, get_premise_term,
};
use crate::{
    ast::*,
    checker::error::{err, rassert},
    utils::MultiSet,
};
use std::collections::HashMap;

pub fn eq_mp(RuleArgs { conclusion, premises, .. }: RuleArgs) -> RuleResult {
    assert_num_premises(premises, 2)?;
    assert_clause_len(conclusion, 1)?;

    let phi_1 = get_premise_term(&premises[0])?;
    let equivalence = get_premise_term(&premises[1])?;
    let (left, right) = match_term_err!((= phi_1 phi_2) = equivalence)?;

    assert_eq(left, phi_1)?;
    assert_eq(right, &conclusion[0])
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
