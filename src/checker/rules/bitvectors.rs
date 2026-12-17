use super::{CheckerError, RuleArgs, RuleResult, assert_eq};
use crate::{
    ast::{Operator, ParamOperator, Rc, Sort, Term, build_term, match_term_err, pool::Pool},
    checker::{
        error::{err, rassert},
        rules::assert_clause_len,
    },
};
use rug::Integer;

fn bitvector_size(pool: &mut Pool, term: &Rc<Term>) -> usize {
    if let Sort::BitVec(size) = pool.sort(term).as_ref() {
        *size as usize
    } else {
        panic!("trying to get size of non-bitvector term: {term}")
    }
}

fn get_term_bits(term: &Rc<Term>, pool: &mut Pool) -> Vec<Rc<Term>> {
    if let Some((Operator::BvBbTerm, args_x)) = term.as_op() {
        args_x.to_vec()
    } else {
        (0..bitvector_size(pool, term))
            .map(|i| {
                let op_args = vec![pool.add(Term::new_int(i))];
                pool.add(Term::ParamOp {
                    op: ParamOperator::BvBitOf,
                    op_args,
                    args: vec![term.clone()],
                })
            })
            .collect()
    }
}

fn ripple_carry_adder(
    x: &[Rc<Term>],
    y: &[Rc<Term>],
    carry: Option<Rc<Term>>,
    pool: &mut Pool,
) -> (Vec<Rc<Term>>, Rc<Term>) {
    let size = x.len();
    let mut carries = vec![carry.unwrap_or_else(|| pool.bool_false())];

    // `carries[i]` is the carry into bit `i`, so `carries[size]` is the carry out
    for i in 1..=size {
        let carry_i = build_term!(
          pool,
            (or
              (and
                {x[i - 1].clone()}
                {y[i - 1].clone()})
              (and
                (xor
                  {x[i - 1].clone()}
                  {y[i - 1].clone()})
                {carries[i - 1].clone()}))
        );
        carries.push(carry_i);
    }

    let res = (0..size)
        .map(|i| build_term!(pool, (xor (xor {x[i].clone()} {y[i].clone()}) {carries[i].clone()})))
        .collect();
    (res, carries.pop().unwrap())
}

fn shift_add_multiplier(x: &Rc<Term>, y: &Rc<Term>, pool: &mut Pool) -> Rc<Term> {
    let size = bitvector_size(pool, x);
    let x = get_term_bits(x, pool);
    let y = get_term_bits(y, pool);

    let false_term = pool.bool_false();
    let shift: Vec<Vec<_>> = (0..size)
        .map(|j| {
            (0..size)
                .map(|i| {
                    // if j <= i { build_term!(pool, (and {x[i-j].clone()} {y[j].clone()})) }
                    if j <= i {
                        build_term!(pool, (and {y[j].clone()} {x[i-j].clone()}))
                    } else {
                        false_term.clone()
                    }
                })
                .collect()
        })
        .collect();

    let mut carry: Vec<Vec<_>> = vec![(0..size).map(|_i| false_term.clone()).collect()];
    let mut res: Vec<Vec<_>> = vec![(0..size).map(|i| shift[0][i].clone()).collect()];

    for j in 1..size {
        // carry^j+1_i+1
        carry.push(vec![false_term.clone()]);
        for i in 1..size {
            let prev_carry = if j < i {
                carry[j][i - 1].clone()
            } else {
                false_term.clone()
            };
            carry[j].push(
                if j < i {
                    build_term!(pool,
                                (or (and {res[j-1][i-1].clone()} {shift[j][i-1].clone()})
                                 (and (xor {res[j-1][i-1].clone()} {shift[j][i-1].clone()}) {prev_carry})
                                )
                    )
                }
                else {false_term.clone()});
        }

        // res^j+1_i
        res.push((0..size)
                      .map(|i| {
                          // res^j_0 = sh^0_0
                          if i == 0 { shift[0][0].clone() }
                          else if j > i { res[i][i].clone() }
                          else {
                              build_term!(pool,
                                    (xor (xor {res[j-1][i].clone()} {shift[j][i].clone()}) {carry[j][i].clone()})
                              )
                          }
                      }).collect());
    }

    pool.add(Term::Op(Operator::BvBbTerm, res[size - 1].clone()))
}

pub fn value(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (v, res_args) = match_term_err!((= v (bbterm ...)) = &conclusion[0])?;

    if let Some((m, size)) = v.as_bitvector() {
        let true_term = pool.bool_true();
        let false_term = pool.bool_false();
        // the number of arguments of bbterm must be the same as the width of v
        if size as usize == res_args.len() {
            // the computed value from res_args must be the same as m
            let mut computed_value = Integer::new();
            for (i, arg) in res_args.iter().enumerate() {
                if *arg == true_term {
                    computed_value =
                        &computed_value + Integer::from(Integer::i_pow_u(2, i.try_into().unwrap()));
                } else if *arg != false_term {
                    return err!("bitblasted const {i}-th arg neither true nor false");
                }
            }
            if m == computed_value {
                return Ok(());
            }
            return err!("const is {m} but bitblasting computes to {computed_value}");
        }
    }
    err!("Not a const being bitblasted.")
}

pub fn var(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (x, res) = match_term_err!((= x res) = &conclusion[0])?;

    rassert!(
        matches!(pool.sort(x).as_ref(), &Sort::BitVec(_)),
        "Could not get BV sort out of (expected-to-be variable) term {x}",
    );
    let x = get_term_bits(x, pool);

    assert_eq(&pool.add(Term::Op(Operator::BvBbTerm, x)), res)
}

pub fn and(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (bvand_args, res) = match_term_err!((= (bvand ...) res) = &conclusion[0])?;

    let size = bitvector_size(pool, &bvand_args[0]);

    // the conjunction is build left-to-right
    let mut i = 1;
    let mut expected_res = bvand_args[0].clone();

    while i < bvand_args.len() {
        let x = get_term_bits(&expected_res, pool);
        let y = get_term_bits(&bvand_args[i], pool);

        let res_args: Vec<_> = (0..size)
            .map(|i| {
                build_term!(
                    pool,
                    (and {x[i].clone()} {y[i].clone()})
                )
            })
            .collect();
        expected_res = pool.add(Term::Op(Operator::BvBbTerm, res_args));
        i += 1;
    }

    assert_eq(&expected_res, res)
}

pub fn or(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (bvor_args, res) = match_term_err!((= (bvor ...) res) = &conclusion[0])?;

    let size = bitvector_size(pool, &bvor_args[0]);

    // the disjunction is build left-to-right
    let mut i = 1;
    let mut expected_res = bvor_args[0].clone();

    while i < bvor_args.len() {
        let x = get_term_bits(&expected_res, pool);
        let y = get_term_bits(&bvor_args[i], pool);

        let res_args: Vec<_> = (0..size)
            .map(|i| {
                build_term!(
                    pool,
                    (or {x[i].clone()} {y[i].clone()})
                )
            })
            .collect();
        expected_res = pool.add(Term::Op(Operator::BvBbTerm, res_args));
        i += 1;
    }

    assert_eq(&expected_res, res)
}

pub fn xor(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (bvxor_args, res) = match_term_err!((= (bvxor ...) res) = &conclusion[0])?;

    let size = bitvector_size(pool, &bvxor_args[0]);

    // the conjunction is build left-to-right
    let mut i = 1;
    let mut expected_res = bvxor_args[0].clone();

    while i < bvxor_args.len() {
        let x = get_term_bits(&expected_res, pool);
        let y = get_term_bits(&bvxor_args[i], pool);

        let res_args: Vec<_> = (0..size)
            .map(|i| {
                build_term!(
                    pool,
                    (xor {x[i].clone()} {y[i].clone()})
                )
            })
            .collect();
        expected_res = pool.add(Term::Op(Operator::BvBbTerm, res_args));
        i += 1;
    }

    assert_eq(&expected_res, res)
}

pub fn xnor(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (x, y, res) = match_term_err!((= (bvxnor x y) res) = &conclusion[0])?;

    let size = bitvector_size(pool, x);
    let x = get_term_bits(x, pool);
    let y = get_term_bits(y, pool);

    let res_args: Vec<_> = (0..size)
        .map(|i| {
            build_term!(
              pool,
              (= {x[i].clone()} {y[i].clone()})
            )
        })
        .collect();

    let expected_res = pool.add(Term::Op(Operator::BvBbTerm, res_args));

    assert_eq(&expected_res, res)
}

pub fn not(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (x, res) = match_term_err!((= (bvnot x) res) = &conclusion[0])?;

    let size = bitvector_size(pool, x);
    let x = get_term_bits(x, pool);

    let res_args: Vec<_> = (0..size)
        .map(|i| {
            build_term!(
              pool,
              (not {x[i].clone()})
            )
        })
        .collect();

    let expected_res = pool.add(Term::Op(Operator::BvBbTerm, res_args));

    assert_eq(&expected_res, res)
}

/// Bitblasts `(bvult x y)`
fn bitblast_ult(pool: &mut Pool, x: &Rc<Term>, y: &Rc<Term>) -> Rc<Term> {
    let size = bitvector_size(pool, x);
    let x = get_term_bits(x, pool);
    let y = get_term_bits(y, pool);

    let mut res = build_term!(pool, (and (not {x[0].clone()}) {y[0].clone()}));

    for i in 1..size {
        res = build_term!(
            pool,
            (or (and (= {x[i].clone()} {y[i].clone()}) {res.clone()})
                (and (not {x[i].clone()}) {y[i].clone()}))
        );
    }
    res
}

pub fn ult(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (x, y, res) = match_term_err!((= (bvult x y) res) = &conclusion[0])?;

    let expected = bitblast_ult(pool, x, y);

    assert_eq(&expected, res)
}

pub fn slt(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (x, y, res) = match_term_err!((= (bvslt x y) res) = &conclusion[0])?;

    let size = bitvector_size(pool, x);
    let x = get_term_bits(x, pool);
    let y = get_term_bits(y, pool);

    // if size is 1, check directly if x, whose only bit is its LSB,
    // is negative (i.e., first bit is 1) and y positive (i.e., it is
    // zero)
    if size == 1 {
        return assert_eq(
            &build_term!(pool, (and {x[0].clone()} (not {y[0].clone()}))),
            res,
        );
    }

    let mut expected_res = build_term!(pool, (and (not {x[0].clone()}) {y[0].clone()}));

    for i in 1..(size - 1) {
        let new_res = build_term!(
            pool,
            (or (and (= {x[i].clone()} {y[i].clone()}) {expected_res.clone()})
                (and (not {x[i].clone()}) {y[i].clone()}))
        );
        expected_res = new_res;
    }

    let new_res = build_term!(
        pool,
        (or
         (and (= {x[size - 1].clone()} {y[size - 1].clone()}) {expected_res.clone()})
         (and {x[size - 1].clone()} (not {y[size - 1].clone()}))
        )
    );
    expected_res = new_res;

    assert_eq(&expected_res, res)
}

pub fn add(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (add_args, res) = match_term_err!((= (bvadd ...) res) = &conclusion[0])?;

    let mut i = 1;
    let mut expected_res = get_term_bits(&add_args[0], pool);
    while i < add_args.len() {
        expected_res = ripple_carry_adder(
            &expected_res,
            &get_term_bits(&add_args[i], pool),
            None,
            pool,
        )
        .0;
        i += 1;
    }
    let expected_res = pool.add(Term::Op(Operator::BvBbTerm, expected_res));
    assert_eq(&expected_res, res)
}

pub fn mult(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (mult_args, res) = match_term_err!((= (bvmul ...) res) = &conclusion[0])?;

    let mut i = 1;
    let mut expected_res = mult_args[0].clone();
    while i < mult_args.len() {
        expected_res = shift_add_multiplier(&expected_res, &mult_args[i], pool);
        i += 1;
    }
    assert_eq(&expected_res, res)
}

pub fn neg(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (x, res) = match_term_err!((= (bvneg x) res) = &conclusion[0])?;

    let size = bitvector_size(pool, x);
    let x = get_term_bits(x, pool);

    let mut carries = vec![pool.bool_true()];

    for i in 1..size {
        let carry_i = build_term!(
          pool,
          (or (and (not {x[i - 1].clone()}) false) (and (xor (not {x[i - 1].clone()}) false) {carries[i - 1].clone()}))
        );
        carries.push(carry_i);
    }

    let res_args: Vec<_> = (0..size)
        .map(|i| {
            build_term!(
              pool,
              (xor (xor (not {x[i].clone()}) false) {carries[i].clone()})
            )
        })
        .collect();

    let expected_res = pool.add(Term::Op(Operator::BvBbTerm, res_args));

    assert_eq(&expected_res, res)
}

pub fn equality(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (x, y, res) = match_term_err!((= (= x y) res) = &conclusion[0])?;

    let size = bitvector_size(pool, x);
    let x = get_term_bits(x, pool);
    let y = get_term_bits(y, pool);

    let expected_res_args: Vec<_> = (0..size)
        .map(|i| {
            build_term!(
                pool,
                (= {x[i].clone()} {y[i].clone()})
            )
        })
        .collect();
    let expected_res = if expected_res_args.len() > 1 {
        pool.add(Term::Op(Operator::And, expected_res_args))
    } else {
        expected_res_args[0].clone()
    };

    assert_eq(&expected_res, res)
}

pub fn comp(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (x, y, res) = match_term_err!((= (bvcomp x y) res) = &conclusion[0])?;

    let size = bitvector_size(pool, x);
    let x = get_term_bits(x, pool);
    let y = get_term_bits(y, pool);

    let expected_res_args: Vec<_> = (0..size)
        .map(|i| {
            build_term!(
                pool,
                (= {x[i].clone()} {y[i].clone()})
            )
        })
        .collect();
    let expected_res = if expected_res_args.len() > 1 {
        pool.add(Term::Op(Operator::And, expected_res_args))
    } else {
        expected_res_args[0].clone()
    };
    let expected_res = build_term!(pool, (bbterm { expected_res }));

    assert_eq(&expected_res, res)
}

//TODO I think this can be redone with build_term_vec.
pub fn extract(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (_, left_j, left_x, right) =
        match_term_err!((= ((_ extract i j) x) (bbterm ...)) = &conclusion[0])?;

    let left_j = left_j.as_integer().unwrap();
    let mut index = left_j;

    if let Some((Operator::BvBbTerm, args)) = left_x.as_op() {
        for (index, arg) in (index.to_usize().unwrap()..).zip(right) {
            assert_eq(&args[index], arg)?;
        }
        return Ok(());
    }

    for arg in right {
        let expected_arg = Term::ParamOp {
            op: ParamOperator::BvBitOf,
            op_args: vec![pool.add(Term::new_int(index.clone()))],
            args: vec![left_x.clone()],
        };
        let new_arg = pool.add(expected_arg);
        assert_eq(&new_arg, arg)?;
        index += 1;
    }
    Ok(())
}

pub fn concat(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (concat_args, res_args) = match_term_err!((= (concat ...) (bbterm ...)) = &conclusion[0])?;

    let mut size = bitvector_size(pool, &concat_args[concat_args.len() - 1]);
    let mut expected_res = get_term_bits(&concat_args[concat_args.len() - 1], pool);

    let mut i = 1;
    while i < concat_args.len() {
        let size_i = bitvector_size(pool, &concat_args[concat_args.len() - 1 - i]);
        expected_res.extend(get_term_bits(&concat_args[concat_args.len() - 1 - i], pool));

        size += size_i;
        i += 1;
    }

    if res_args.len() != size {
        return err!(
            "Concat size {} different from sum of argument size {}",
            res_args.len(),
            size,
        );
    }
    assert_eq(
        &pool.add(Term::Op(Operator::BvBbTerm, expected_res)),
        &pool.add(Term::Op(Operator::BvBbTerm, res_args.to_vec())),
    )
}

pub fn sign_extend(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (i, x, res) = match_term_err!((= ((_ sign_extend i) x) res) = &conclusion[0])?;

    let i = i.as_integer().unwrap().to_usize().unwrap();
    if i == 0 {
        return assert_eq(x, res);
    }

    let size = bitvector_size(pool, x);
    let mut x = get_term_bits(x, pool);

    for _j in 0..i {
        x.push(x[size - 1].clone());
    }

    let expected_res = pool.add(Term::Op(Operator::BvBbTerm, x));
    assert_eq(&expected_res, res)
}

/// Bitblasts an application of either `bvshl`, `bvlshr` or `bvashr`.
fn bitblast_shift_op(pool: &mut Pool, op: Operator, x: &Rc<Term>, y: &Rc<Term>) -> Rc<Term> {
    let size = bitvector_size(pool, x);

    // First, we will need to bitblast a term that corresponds to `(bvult y size)`. Like cvc5, we
    // bitblast `size` as a constant, so its bits are `true` and `false`
    let size_bits = (0..size)
        .map(|i| match size.checked_shr(i as u32) {
            Some(s) if s & 1 == 1 => pool.bool_true(),
            _ => pool.bool_false(),
        })
        .collect();
    let size_term = pool.add(Term::Op(Operator::BvBbTerm, size_bits));
    let y_ult_size = bitblast_ult(pool, y, &size_term);

    let x = get_term_bits(x, pool);
    let y = get_term_bits(y, pool);

    let sign_bit = x.last().unwrap().clone();
    let mut res = x;

    // We only need to check the bits upto k = ceil(log2(size)). Note that ilog2 rounds down, so we
    // add 1 if it's not an exact power of 2
    let k = size.ilog2() as usize + if size.is_power_of_two() { 0 } else { 1 };

    for (s, ys) in y.into_iter().enumerate().take(k) {
        let previous = res.clone();
        let thresh = 1 << s;
        for i in 0..size {
            let ys = ys.clone();
            res[i] = match op {
                Operator::BvShl => {
                    if i < thresh {
                        build_term!(pool, (ite {ys} {pool.bool_false()} {previous[i].clone()}))
                    } else {
                        build_term!(pool,
                            (ite {ys} {previous[i - thresh].clone()} {previous[i].clone()}))
                    }
                }
                Operator::BvLShr => {
                    if i + thresh >= size {
                        build_term!(pool, (ite {ys} false {previous[i].clone()}))
                    } else {
                        build_term!(pool,
                            (ite (not {ys}) {previous[i].clone()} {previous[i + thresh].clone()}))
                    }
                }
                Operator::BvAShr => {
                    if i + thresh >= size {
                        build_term!(pool, (ite {ys} {sign_bit.clone()} {previous[i].clone()}))
                    } else {
                        build_term!(pool,
                            (ite (not {ys}) {previous[i].clone()} {previous[i + thresh].clone()}))
                    }
                }
                _ => unreachable!(),
            };
        }
    }

    // Shifting by the width or more gives zero, or the sign bit for `bvashr`
    let overflow = match op {
        Operator::BvAShr => sign_bit,
        _ => pool.bool_false(),
    };
    for bit in &mut res {
        *bit = build_term!(pool, (ite {y_ult_size.clone()} {bit.clone()} {overflow.clone()}));
    }

    pool.add(Term::Op(Operator::BvBbTerm, res))
}

pub fn shl(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (x, y, res) = match_term_err!((= (bvshl x y) res) = &conclusion[0])?;

    let expected = bitblast_shift_op(pool, Operator::BvShl, x, y);

    assert_eq(&expected, res)
}

pub fn lshr(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (x, y, res) = match_term_err!((= (bvlshr x y) res) = &conclusion[0])?;

    let expected = bitblast_shift_op(pool, Operator::BvLShr, x, y);

    assert_eq(&expected, res)
}

pub fn ashr(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (x, y, res) = match_term_err!((= (bvashr x y) res) = &conclusion[0])?;

    let expected = bitblast_shift_op(pool, Operator::BvAShr, x, y);

    assert_eq(&expected, res)
}

// Returns a quotient/remainder pair
fn bitblast_udiv_urem_rec(
    pool: &mut Pool,
    x: &[Rc<Term>],
    y: &[Rc<Term>],
    n: usize,
) -> (Vec<Rc<Term>>, Vec<Rc<Term>>) {
    fn shift_right(pool: &mut Pool, v: &mut [Rc<Term>]) {
        v.rotate_left(1); // Rust and SMT-LIB disagree on endianness
        *v.last_mut().unwrap() = pool.bool_false();
    }

    fn shift_left(pool: &mut Pool, v: &mut [Rc<Term>]) {
        v.rotate_right(1); // Rust and SMT-LIB disagree on endianness
        *v.first_mut().unwrap() = pool.bool_false();
    }

    if n == 0 || x.iter().all(|xi| xi.is_bool_false()) {
        let zero = vec![pool.bool_false(); x.len()];
        return (zero.clone(), zero);
    }

    let mut x1 = x.to_vec();
    shift_right(pool, &mut x1);

    let (mut q1, mut r1) = bitblast_udiv_urem_rec(pool, &x1, y, n - 1);

    shift_left(pool, &mut q1);
    shift_left(pool, &mut r1);

    let one_if_odd = build_term!(pool, (ite (= {x[0].clone()} true) true false));

    let (mut r1_shift_add, _) = ripple_carry_adder(
        &r1,
        &vec![pool.bool_false(); x.len()],
        Some(one_if_odd),
        pool,
    );
    let not_y: Vec<_> = y
        .iter()
        .map(|yi| build_term!(pool, (not {yi.clone()})))
        .collect();

    let (r1_minus_y, co1) = ripple_carry_adder(&r1_shift_add, &not_y, Some(pool.bool_true()), pool);
    let sign = build_term!(pool, (not { co1 }));
    q1[0] = build_term!(pool, (ite {sign.clone()} {q1[0].clone()} true));

    for (bit, diff) in r1_shift_add.iter_mut().zip(r1_minus_y) {
        *bit = build_term!(pool, (ite {sign.clone()} {bit.clone()} {diff}));
    }

    let (_, co2) = ripple_carry_adder(x, &not_y, Some(pool.bool_true()), pool);
    let x_lt_y = build_term!(pool, (not { co2 }));

    let (quot, rem) = (0..x.len())
        .map(|i| {
            let q = build_term!(pool, (ite {x_lt_y.clone()} false {q1[i].clone()}));
            let r =
                build_term!(pool, (ite {x_lt_y.clone()} {x[i].clone()} {r1_shift_add[i].clone()}));
            (q, r)
        })
        .unzip();
    (quot, rem)
}

fn bitblast_udiv_urem(
    pool: &mut Pool,
    x: &Rc<Term>,
    y: &Rc<Term>,
) -> (Vec<Rc<Term>>, Vec<Rc<Term>>) {
    let [x, y] = [x, y].map(|t| get_term_bits(t, pool));

    let (quot, rem) = bitblast_udiv_urem_rec(pool, &x, &y, x.len());

    let y_is_zero = {
        let args: Vec<_> = y
            .into_iter()
            .map(|yi| build_term!(pool, (= {yi} false)))
            .collect();
        if args.len() > 1 {
            pool.add(Term::Op(Operator::And, args))
        } else {
            args[0].clone()
        }
    };

    let quot = quot
        .into_iter()
        .map(|qi| build_term!(pool, (ite {y_is_zero.clone()} true {qi})))
        .collect();
    let rem = rem
        .into_iter()
        .zip(x)
        .map(|(ri, xi)| build_term!(pool, (ite {y_is_zero.clone()} {xi} {ri})))
        .collect();
    (quot, rem)
}

pub fn udiv(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (x, y, res) = match_term_err!((= (bvudiv x y) res) = &conclusion[0])?;

    let (expected, _) = bitblast_udiv_urem(pool, x, y);
    let expected = pool.add(Term::Op(Operator::BvBbTerm, expected));

    assert_eq(&expected, res)
}

pub fn urem(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_clause_len(conclusion, 1)?;
    let (x, y, res) = match_term_err!((= (bvurem x y) res) = &conclusion[0])?;

    let (_, expected) = bitblast_udiv_urem(pool, x, y);
    let expected = pool.add(Term::Op(Operator::BvBbTerm, expected));

    assert_eq(&expected, res)
}

pub fn bitwise_slicing(RuleArgs { conclusion, pool, .. }: RuleArgs) -> RuleResult {
    // NOTE: This implementation for `bv_bitwise_slicing` is still a work in progress. This is not
    // a standardized rule in Alethe (it's a cvc5 extension), and the documentation for it is a bit
    // unclear, and doesn't match the way the rule is used in actual proofs.
    //
    // Given that, this is a best-effort attempt to cover common `bv_bitwise_slicing` uses, while
    // remaining simple enough to be obviously valid. Once this rule is standardized or documented
    // better, this implementation should be revisited.

    assert_clause_len(conclusion, 1)?;
    let (a, c, slices) = match_term_err!((= (bvand a c) (concat ...)) = &conclusion[0])?;

    let width = bitvector_size(pool, c);
    let mut done = width.into();
    for slice in slices {
        let (i, j, slice_a, slice_c) =
            match_term_err!((bvand ((_ extract i j) a) ((_ extract i j) c)) = slice)?;

        let expected = done - 1;
        if i.as_integer_err()? != expected {
            return Err(CheckerError::ExpectedInteger(expected, i.clone()));
        }
        done = j.as_integer_err()?;

        assert_eq(a, slice_a)?;
        assert_eq(c, slice_c)?;
    }
    if done != 0 {
        err!("slices didn't cover entire term!")
    } else {
        Ok(())
    }
}
