pub mod clausification;
pub mod quantifiers;
pub mod reflexivity;
pub mod subproof;
pub mod tautology;

use super::*;
use crate::{
    ast::*,
    utils::{DedupIterator, HashMapStack},
};

pub(super) struct PolyeqElaborator<'a> {
    ids: &'a mut IdHelper,
    root_depth: usize,
    cache: HashMapStack<(Rc<Term>, Rc<Term>), Rc<ProofNode>>,
    checker: Polyeq,
    context: Option<ContextStack>,
}

impl<'a> PolyeqElaborator<'a> {
    pub fn new(id_helper: &'a mut IdHelper, root_depth: usize, is_alpha_equivalence: bool) -> Self {
        Self {
            ids: id_helper,
            root_depth,
            cache: HashMapStack::new(),
            checker: Polyeq::new()
                .mod_reordering(true)
                .alpha_equiv(is_alpha_equivalence),
            context: is_alpha_equivalence.then(ContextStack::new),
        }
    }

    /// Takes two terms that are equal modulo reordering of equalities, and returns a premise that
    /// proves their equality. Returns an error if their polyequality can't be elaborated.
    pub fn elaborate(
        &mut self,
        pool: &mut Pool,
        a: Rc<Term>,
        b: Rc<Term>,
    ) -> Result<Rc<ProofNode>, ElaborationError> {
        let key = (a, b);

        // We cannot safely reuse a derived equality if it's from an outer subproof, so we must use
        // `get_top` here
        if let Some(p) = self.cache.get_top(&key) {
            return Ok(p.clone());
        }
        let (a, b) = key.clone();
        let result = self.elaborate_impl(pool, a, b)?;
        self.cache.insert(key, result.clone());
        Ok(result)
    }

    fn elaborate_impl(
        &mut self,
        pool: &mut Pool,
        a: Rc<Term>,
        b: Rc<Term>,
    ) -> Result<Rc<ProofNode>, ElaborationError> {
        let unsupported = |a: &Rc<Term>, b: &Rc<Term>| {
            Err(ElaborationError::UnsupportedPolyeq(a.clone(), b.clone()))
        };

        if self.directly_eq(pool, &a, &b) {
            let id = self.ids.next_id();
            return Ok(add_refl_step(pool, a, b, id, self.depth()));
        }

        if let Some((a_left, a_right)) = match_term!((= x y) = a)
            && let Some((b_left, b_right)) = match_term!((= x y) = b)
            && self.polyeq(pool, a_left, b_right)
            && self.polyeq(pool, a_right, b_left)
        {
            let [a_left, a_right, b_left, b_right] =
                [a_left, a_right, b_left, b_right].map(Clone::clone);
            return self.flip_equality(pool, (a, a_left, a_right), (b, b_left, b_right));
        }

        match (a.as_ref(), b.as_ref()) {
            (Term::App(a_func, a_args), Term::App(b_func, b_args)) => {
                if a_func != b_func || a_args.len() != b_args.len() {
                    return unsupported(&a, &b);
                }
                self.build_cong(pool, (&a, &b), (a_args, b_args))
            }
            (Term::Op(a_op, a_args), Term::Op(b_op, b_args)) => {
                if a_op != b_op {
                    // TODO: elaborate the expansion of chainable operators
                    unsupported(&a, &b)
                } else if a_args.len() != b_args.len() {
                    // We only support the case where one of the terms is the n-ary application,
                    // and the other is its expansion into binary applications
                    let (nary, binary) = match (a_args.len(), b_args.len()) {
                        (2, n) if n > 2 => (b_args, &a),
                        (n, 2) if n > 2 => (a_args, &b),
                        _ => return unsupported(&a, &b),
                    };
                    self.elaborate_assoc(pool, *a_op, nary, binary)
                } else {
                    self.build_cong(pool, (&a, &b), (a_args, b_args))
                }
            }

            // Since `choice` and `lambda` terms are not in the SMT-LIB standard, they cannot appear
            // in the premises of a proof, so we would never need to elaborate polyequalities that
            // use these terms.
            (Term::Binder(Binder::Choice | Binder::Lambda, _, _), _)
            | (_, Term::Binder(Binder::Choice | Binder::Lambda, _, _)) => unsupported(&a, &b),
            (Term::Binder(a_q, a_bindings, a_inner), Term::Binder(b_q, b_bindings, b_inner)) => {
                assert_eq!(a_q, b_q);

                let args: Vec<_> = match &mut self.context {
                    None => {
                        assert_eq!(a_bindings, b_bindings);

                        let variable_args = a_bindings.iter().cloned().map(AnchorArg::Variable);

                        let assign_args = a_bindings.iter().map(|(name, sort)| {
                            let value = pool.add(Term::new_var(name, sort.clone()));
                            AnchorArg::Assign((name.clone(), sort.clone()), value)
                        });

                        variable_args.chain(assign_args).collect()
                    }
                    Some(c) => {
                        let a_sorts = a_bindings.iter().map(|(_, sort)| sort);
                        assert!(a_sorts.eq(b_bindings.iter().map(|(_, sort)| sort)));

                        let variable_args = a_bindings
                            .iter()
                            .chain(b_bindings)
                            .dedup()
                            .cloned()
                            .map(AnchorArg::Variable);

                        let assign_args =
                            a_bindings.iter().zip(b_bindings).map(|((name, sort), b)| {
                                AnchorArg::Assign(
                                    (name.clone(), sort.clone()),
                                    pool.add(b.clone().into()),
                                )
                            });

                        let args: Vec<_> = variable_args.chain(assign_args).collect();
                        c.push(&args);
                        args
                    }
                };

                self.open_subproof();
                let previous = self.elaborate(pool, a_inner.clone(), b_inner.clone())?;

                if let Some(c) = &mut self.context {
                    c.pop();
                }
                let last_step = StepNode {
                    id: String::new(), // this will be overwritten later
                    depth: self.depth(),
                    clause: vec![build_term!(pool, (= {a.clone()} {b.clone()}))],
                    rule: "bind".to_owned(),
                    previous_step: Some(previous),
                    ..Default::default()
                };
                Ok(self.close_subproof(args, last_step, Vec::new()))
            }

            (Term::Let(a_bindings, a_inner), Term::Let(b_bindings, b_inner)) => {
                assert_eq!(a_bindings.len(), b_bindings.len());

                let args: Vec<_> = a_bindings
                    .iter()
                    .map(|(name, value)| AnchorArg::Variable((name.clone(), pool.sort(value))))
                    .collect();

                // The values of the binding lists in the `let` terms may not be syntactically
                // identical, in which case we need to prove their equality so the `bind_let` step
                // is valid.
                let premises: Vec<_> = a_bindings
                    .iter()
                    .zip(b_bindings)
                    .filter_map(|(a, b)| {
                        assert_eq!(a.0, b.0);
                        if a.1 == b.1 {
                            None
                        } else {
                            Some(self.elaborate(pool, a.1.clone(), b.1.clone()))
                        }
                    })
                    .collect::<Result<_, _>>()?;

                if let Some(c) = &mut self.context {
                    c.push(&args);
                }
                self.open_subproof();
                let previous = self.elaborate(pool, a_inner.clone(), b_inner.clone())?;
                if let Some(c) = &mut self.context {
                    c.pop();
                }
                let last_step = StepNode {
                    id: String::new(), // this will be overwritten later
                    depth: self.depth(),
                    clause: vec![build_term!(pool, (= {a.clone()} {b.clone()}))],
                    rule: "bind_let".to_owned(),
                    premises: premises.clone(),
                    args: Vec::new(),
                    previous_step: Some(previous),
                };
                // The premises to the `bind_let` step are outbound, so we need to pass them to
                // `close_subproof`
                Ok(self.close_subproof(args, last_step, premises))
            }
            // If one of the terms is a constant, but they are still polyequal, we can't break it up
            // into smaller parts, so we just use a direct refl step. This is hack to deal with the
            // case where one of the terms was passed as a GMP-style constant.
            _ if (a.is_const() || b.is_const()) && self.polyeq(pool, &a, &b) => {
                let id = self.ids.next_id();
                Ok(add_refl_step(pool, a, b, id, self.depth()))
            }
            _ => unsupported(&a, &b),
        }
    }

    fn depth(&mut self) -> usize {
        self.root_depth + self.cache.height() - 1
    }

    /// Returns `true` if the terms are directly equal, modulo application of the current context.
    fn directly_eq(&mut self, pool: &mut Pool, a: &Rc<Term>, b: &Rc<Term>) -> bool {
        match &mut self.context {
            Some(c) => c.apply(pool, a) == *b,
            None => a == b,
        }
    }

    /// Returns `true` if the terms are equal modulo reordering of inequalities, and modulo
    /// application of the current context.
    fn polyeq(&mut self, pool: &mut Pool, a: &Rc<Term>, b: &Rc<Term>) -> bool {
        match &mut self.context {
            Some(c) => self.checker.eq(&c.apply(pool, a), b),
            None => self.checker.eq(a, b),
        }
    }

    fn build_cong(
        &mut self,
        pool: &mut Pool,
        (a, b): (&Rc<Term>, &Rc<Term>),
        (a_args, b_args): (&[Rc<Term>], &[Rc<Term>]),
    ) -> Result<Rc<ProofNode>, ElaborationError> {
        let clause = vec![build_term!(pool, (= {a.clone()} {b.clone()}))];
        let premises = a_args
            .iter()
            .zip(b_args)
            .filter_map(|(a, b)| {
                if a == b {
                    None
                } else {
                    Some(self.elaborate(pool, a.clone(), b.clone()))
                }
            })
            .collect::<Result<_, _>>()?;

        Ok(Rc::new(ProofNode::Step(StepNode {
            id: self.ids.next_id(),
            depth: self.depth(),
            clause,
            rule: "cong".to_owned(),
            premises,
            ..Default::default()
        })))
    }

    fn flip_equality(
        &mut self,
        pool: &mut Pool,
        (a, a_left, a_right): (Rc<Term>, Rc<Term>, Rc<Term>),
        (b, b_left, b_right): (Rc<Term>, Rc<Term>, Rc<Term>),
    ) -> Result<Rc<ProofNode>, ElaborationError> {
        // Let's define:
        //     a := (= x y)
        //     b := (= y' x')
        // The simpler case that we have to consider is when x equals x' and y equals y'
        // (syntactically), that is, if we just flip the b equality, the terms will be
        // syntactically equal. In this case, we can simply introduce an `eq_symmetric` step that
        // derives `(= (= x y) (= y x))`.
        //
        // The more complex case happens when x is equal to x', but they are not syntactically
        // identical, or the same is true with y and y'. This can happen if they are equal modulo
        // reordering of equalities, or if they are equal modulo the application of the current
        // context (in the case of alpha equivalence).
        //
        // In this case, we need to elaborate the polyequality between x and x' (or y and y'), and
        // from that, prove that `(= (= x y) (= y' x'))`. We do that by first proving that
        // `(= x x')` (1) and `(= y y')` (2). Then, we introduce a `cong` step that uses (1) and (2)
        // to show that `(= (= x y) (= x' y'))` (3). After that, we add an `eq_symmetric` step
        // that derives `(= (= x' y') (= y' x'))` (4). Finally, we introduce a `trans` step with
        // premises (3) and (4) that proves `(= (= x y) (= y' x'))`. The general format looks like
        // this:
        //
        //     ...
        //     (step t1 (cl (= x x')) ...)
        //     ...
        //     (step t2 (cl (= y y')) ...)
        //     (step t3 (cl (= (= x y) (= x' y'))) :rule cong :premises (t1 t2))
        //     (step t4 (cl (= (= x' y') (= y' x'))) :rule eq_symmetric)
        //     (step t5 (cl (= (= x y) (= y' x'))) :rule trans :premises (t3 t4))
        //
        // If x equals x' syntactically, we can omit the derivation of step `t1`, and remove that
        // premise from step `t3`. We can do the same with step `t2` if y equals y' syntactically.
        // Of course, if both x == x' and y == y', we fallback to the simpler case, where we only
        // need to introduce an `eq_symmetric` step.

        // Simpler case
        if a_left == b_right && a_right == b_left {
            return Ok(Rc::new(ProofNode::Step(StepNode {
                id: self.ids.next_id(),
                depth: self.depth(),
                clause: vec![build_term!(pool, (= {a} {b}))],
                rule: "eq_symmetric".to_owned(),
                ..Default::default()
            })));
        }

        // To create the `cong` step that derives `(= (= x y) (= x' y'))`, we use the `build_cong`
        // method. This method also creates the steps that prove `(= x x')` and `(= y y')`, if
        // needed.
        let flipped_b = build_term!(pool, (= {b_right.clone()} {b_left.clone()}));
        let cong_step = self.build_cong(
            pool,
            (&a, &flipped_b),
            (&[a_left, a_right], &[b_right, b_left]),
        )?;

        let equiv_step = Rc::new(ProofNode::Step(StepNode {
            id: self.ids.next_id(),
            depth: self.depth(),
            clause: vec![build_term!(pool, (= {flipped_b} {b.clone()}))],
            rule: "eq_symmetric".to_owned(),
            ..Default::default()
        }));

        Ok(add_trans_step(
            pool,
            [cong_step, equiv_step],
            self.ids.next_id(),
        ))
    }

    fn open_subproof(&mut self) {
        self.cache.push_scope();
        self.ids.push();
    }

    fn close_subproof(
        &mut self,
        args: Vec<AnchorArg>,
        mut last_step: StepNode,
        outbound_premises: Vec<Rc<ProofNode>>,
    ) -> Rc<ProofNode> {
        self.cache.pop_scope();
        self.ids.pop();

        // We overwrite the last step id to be correct in relation to the outer subproof
        last_step.id = self.ids.next_id();

        Rc::new(ProofNode::Subproof(SubproofNode {
            last_step: Rc::new(ProofNode::Step(last_step)),
            // this is only used for `bind` and `bind_let`, which can't discharge any assumptions
            assumptions: Vec::new(),
            args,
            outbound_premises,
            extra_steps: Vec::new(),
        }))
    }

    fn elaborate_assoc(
        &mut self,
        pool: &mut Pool,
        op: Operator,
        nary: &[Rc<Term>],
        binary: &Rc<Term>,
    ) -> Result<Rc<ProofNode>, ElaborationError> {
        if !matches!(
            op.nary_case(),
            Some(NaryCase::RightAssoc | NaryCase::LeftAssoc)
        ) {
            let nary = pool.add(Term::Op(op, nary.to_vec()));
            return Err(ElaborationError::UnsupportedPolyeq(nary, binary.clone()));
        }
        let mut premises = Vec::new();
        let mut normalized_args = self.get_assoc_premises(pool, &mut premises, op, nary, binary)?;

        if premises.is_empty() {
            let nary = pool.add(Term::Op(op, nary.to_vec()));
            return Ok(Rc::new(ProofNode::Step(StepNode {
                id: self.ids.next_id(),
                depth: self.depth(),
                clause: vec![build_term!(pool, (= {nary} {binary.clone()}))],
                rule: "nary_elim".to_owned(),
                ..Default::default()
            })));
        }

        if op.nary_case() == Some(NaryCase::RightAssoc) {
            normalized_args.reverse();
        }

        let nary = pool.add(Term::Op(op, nary.to_vec()));
        let normalized = pool.add(Term::Op(op, normalized_args));
        let cong_step = Rc::new(ProofNode::Step(StepNode {
            id: self.ids.next_id(),
            depth: self.depth(),
            clause: vec![build_term!(pool, (= {nary.clone()} {normalized.clone()}))],
            rule: "cong".to_owned(),
            premises,
            ..Default::default()
        }));
        let nary_elim_step = Rc::new(ProofNode::Step(StepNode {
            id: self.ids.next_id(),
            depth: self.depth(),
            clause: vec![build_term!(pool, (= {normalized.clone()} {binary.clone()}))],
            rule: "nary_elim".to_owned(),
            ..Default::default()
        }));

        Ok(add_trans_step(
            pool,
            [cong_step, nary_elim_step],
            self.ids.next_id(),
        ))
    }

    fn get_assoc_premises(
        &mut self,
        pool: &mut Pool,
        premises: &mut Vec<Rc<ProofNode>>,
        op: Operator,
        nary: &[Rc<Term>],
        binary: &Rc<Term>,
    ) -> Result<Vec<Rc<Term>>, ElaborationError> {
        let is_right = op.nary_case() == Some(NaryCase::RightAssoc);
        let (nary_head, nary_tail) = match nary {
            [] => {
                let nary = pool.add(Term::Op(op, Vec::new()));
                return Err(ElaborationError::UnsupportedPolyeq(nary, binary.clone()));
            }
            [single] => {
                if single != binary {
                    premises.push(self.elaborate(pool, single.clone(), binary.clone())?);
                }
                return Ok(vec![binary.clone()]);
            }
            [first, rest @ ..] if is_right => (first, rest),
            [rest @ .., last] => (last, rest),
        };

        let (binary_head, binary_tail) = match binary.as_op() {
            Some((inner_op, [l, r])) if inner_op == op => {
                if is_right {
                    (l, r)
                } else {
                    (r, l)
                }
            }
            _ => {
                let nary = pool.add(Term::Op(op, nary.to_vec()));
                return Err(ElaborationError::UnsupportedPolyeq(nary, binary.clone()));
            }
        };

        if nary_head != binary_head {
            premises.push(self.elaborate(pool, nary_head.clone(), binary_head.clone())?);
        }

        let mut args = self.get_assoc_premises(pool, premises, op, nary_tail, binary_tail)?;
        args.push(binary_head.clone());
        Ok(args)
    }
}
