use super::{IdHelper, error::ElaborationError};
use crate::{
    ast::{ProofNode, Rc, StepNode, Term, pool::Pool},
    checker::error::CheckerError,
    resolution::{Literal, ResolutionError, literal_to_term},
    utils::MultiSet,
};
use rapidhash::{HashMapExt, HashSetExt, RapidHashMap, RapidHashSet};

fn literals_to_clause(pool: &mut Pool, clause: &[Literal]) -> Vec<Rc<Term>> {
    clause.iter().map(|l| literal_to_term(pool, *l)).collect()
}

struct ResolutionPremise<'a> {
    node: Rc<ProofNode>,
    clause: Vec<Literal<'a>>,
    pivot: Option<(Literal<'a>, bool)>,
}

impl<'a> ResolutionPremise<'a> {
    fn from_step(step: &'a StepNode) -> Vec<Self> {
        let pairs = step.args.as_chunks::<2>().0.iter();
        let pivots = std::iter::once(None).chain(pairs.map(|[pivot, polarity]| {
            Some((pivot.remove_all_negations(), polarity.is_bool_true()))
        }));
        step.premises
            .iter()
            .zip(pivots)
            .map(|(node, pivot)| {
                let clause = node.clause().iter().map(Rc::remove_all_negations).collect();
                ResolutionPremise { node: node.clone(), clause, pivot }
            })
            .collect()
    }
}

fn apply_naive_resolution<'a>(
    pool: &mut Pool,
    premises: &[ResolutionPremise<'a>],
) -> Result<Vec<Literal<'a>>, ResolutionError> {
    assert!(premises.len() >= 2);

    let mut current = premises[0].clause.clone();

    for ResolutionPremise { clause, pivot, .. } in &premises[1..] {
        let (pivot, polarity) = pivot.unwrap();

        let negated_pivot = (pivot.0 + 1, pivot.1);
        let (pivot_in_current, pivot_in_next) = if polarity {
            (pivot, negated_pivot)
        } else {
            (negated_pivot, pivot)
        };

        let pos = (current.iter().position(|x| x == &pivot_in_current)).ok_or_else(|| {
            ResolutionError::PivotNotFound(literal_to_term(pool, pivot_in_current))
        })?;
        current.remove(pos);

        let mut found = false;
        for &t in clause {
            if !found && t == pivot_in_next {
                found = true;
            } else {
                current.push(t);
            }
        }

        if !found {
            let p = literal_to_term(pool, pivot_in_next);
            return Err(ResolutionError::PivotNotFound(p));
        }
    }

    Ok(current)
}

fn check_clauses_are_compatible(
    got: &[Rc<Term>],
    target: &[Rc<Term>],
) -> Result<(), ResolutionError> {
    let [got, target]: [indexmap::IndexSet<_>; 2] =
        [got, target].map(|clause| clause.iter().collect());
    if let Some(&extra) = target.difference(&got).next() {
        return Err(ResolutionError::ExtraTermInConclusion(extra.clone()));
    }
    if let Some(&missing) = got.difference(&target).next() {
        return Err(ResolutionError::MissingTermInConclusion(missing.clone()));
    }
    Ok(())
}

pub fn uncrowd_resolution(
    pool: &mut Pool,
    step: &StepNode,
    rotate_premises: bool,
) -> Result<Rc<ProofNode>, ElaborationError> {
    if step.premises.len() < 2 {
        return Err(CheckerError::WrongNumberOfPremises((2..).into(), step.premises.len()).into());
    }
    if step.args.is_empty() {
        return Err(ElaborationError::UncrowdMissingPivots);
    } else {
        let expected = 2 * (step.premises.len() - 1);
        if step.args.len() != expected {
            return Err(CheckerError::WrongNumberOfArgs(expected.into(), step.args.len()).into());
        }
    }

    let target_conclusion: RapidHashSet<_> =
        step.clause.iter().map(Rc::remove_all_negations).collect();

    let mut premises = ResolutionPremise::from_step(step);

    let naive_conclusion = apply_naive_resolution(pool, &premises)?;

    let mut literals_info =
        find_crowding_literals(&naive_conclusion, &target_conclusion, &premises);

    if rotate_premises {
        premises = reorder_premises(&literals_info, premises);
        // Since the premises changed, we recompute the literals info. In theory it might be more
        // efficient to do this as we reorder the premises, but it's very tricky and bug-prone.
        literals_info = find_crowding_literals(&naive_conclusion, &target_conclusion, &premises);
    }

    let mut contractions = find_needed_contractions(literals_info);
    if contractions.last() != Some(&premises.len()) {
        contractions.push(premises.len());
    }

    let mut previous_cut = 0;
    let mut ids = IdHelper::new(&step.id);

    for cut in contractions {
        let (node, clause) = add_partial_resolution_step(
            pool,
            &mut ids,
            step.depth,
            &premises[previous_cut..cut],
            &step.clause,
        )?;
        premises[cut - 1] = ResolutionPremise { node, clause, pivot: None };
        previous_cut = cut - 1;
    }

    let mut final_step = premises[previous_cut].node.as_step().unwrap().clone();

    // Make sure there are no missing or extra terms in the conclusion
    check_clauses_are_compatible(&final_step.clause, &step.clause)?;

    if final_step.clause.len() != step.clause.len() {
        let clause = get_weakening_clause(&final_step.clause, &step.clause)?;
        final_step = StepNode {
            id: ids.next_id(),
            depth: step.depth,
            clause,
            rule: "weakening".to_owned(),
            premises: vec![Rc::new(ProofNode::Step(final_step))],
            ..Default::default()
        }
    }

    // We might need to add a reordering step
    if final_step.clause != step.clause {
        final_step = StepNode {
            id: ids.next_id(),
            depth: step.depth,
            clause: step.clause.clone(),
            rule: "reordering".to_owned(),
            premises: vec![Rc::new(ProofNode::Step(final_step))],
            ..Default::default()
        }
    }

    // To make sure elaboration is idempotent, we need to change the last id to match the original
    // step's id
    final_step.id = step.id.clone();
    Ok(Rc::new(ProofNode::Step(final_step)))
}

fn add_partial_resolution_step<'a>(
    pool: &mut Pool,
    ids: &mut IdHelper,
    depth: usize,
    premises: &[ResolutionPremise<'a>],
    final_target: &[Rc<Term>],
) -> Result<(Rc<ProofNode>, Vec<Literal<'a>>), ElaborationError> {
    // If the first premise has to be contracted before its first resolution, we only get that
    // premise, and there is nothing to resolve
    let (resolution_step, mut conclusion) = if let [premise] = premises {
        (premise.node.clone(), premise.clause.clone())
    } else {
        let conclusion = apply_naive_resolution(pool, premises)?;

        let args: Vec<_> = premises[1..]
            .iter()
            .flat_map(|p| {
                let (literal, polarity) = p.pivot.unwrap();
                [literal_to_term(pool, literal), pool.bool_constant(polarity)]
            })
            .collect();

        let resolution_step = Rc::new(ProofNode::Step(StepNode {
            id: ids.next_id(),
            depth,
            clause: literals_to_clause(pool, &conclusion),
            rule: "resolution".to_owned(),
            premises: premises.iter().map(|p| p.node.clone()).collect(),
            args,
            previous_step: None,
        }));

        if resolution_step.clause() == final_target {
            return Ok((resolution_step, conclusion));
        }
        (resolution_step, conclusion)
    };

    let original_len = conclusion.len();
    let new_conclusion = {
        let mut seen = RapidHashSet::new();
        conclusion.retain(|elem| seen.insert(*elem));
        conclusion
    };
    let needs_contraction = new_conclusion.len() != original_len;

    if needs_contraction {
        let contracted_clause = literals_to_clause(pool, &new_conclusion);
        let contraction_step = Rc::new(ProofNode::Step(StepNode {
            id: ids.next_id(),
            depth,
            clause: contracted_clause,
            rule: "contraction".to_owned(),
            premises: vec![resolution_step],
            args: Vec::new(),
            previous_step: None,
        }));
        Ok((contraction_step, new_conclusion))
    } else {
        Ok((resolution_step, new_conclusion))
    }
}

fn get_weakening_clause(
    current: &[Rc<Term>],
    target: &[Rc<Term>],
) -> Result<Vec<Rc<Term>>, ResolutionError> {
    let mut missing: MultiSet<_> = target.iter().collect();
    for term in current {
        // This should be ensured since we're calling `check_clauses_are_compatible` beforehand, but
        // it doesn't hurt to double check
        if missing.get(&term) == 0 {
            return Err(ResolutionError::MissingTermInConclusion(term.clone()));
        }
        missing.remove(&term);
    }

    let mut result = current.to_vec();
    result.extend(missing.into_iter().cloned());
    Ok(result)
}

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
struct LiteralInfo {
    is_crowding: bool,
    last_inclusion: usize,
    eliminator: usize,

    // Polarity with which the crowding literal appears on the left-hand clause. I.e., `true` if the
    // eliminator literal is the crowding literal +1 negation, `false` if it is -1 negation
    polarity: bool,
}

fn find_crowding_literals<'a>(
    naive_conclusion: &[Literal<'a>],
    target_conclusion: &RapidHashSet<Literal<'a>>,
    premises: &[ResolutionPremise<'a>],
) -> RapidHashMap<Literal<'a>, LiteralInfo> {
    // Giving a hint of the capacity needed is good for performance
    let mut literals: RapidHashMap<Literal<'a>, LiteralInfo> =
        RapidHashMap::with_capacity(premises.iter().map(|p| p.clause.len()).sum());

    naive_conclusion
        .iter()
        .filter(|lit| !target_conclusion.contains(lit))
        .for_each(|lit| literals.entry(*lit).or_default().is_crowding = true);

    for (i, p) in premises.iter().enumerate() {
        for lit in &p.clause {
            literals.entry(*lit).or_default().last_inclusion = i;
        }
    }
    for (i, p) in premises[1..].iter().enumerate() {
        let (pivot, polarity) = p.pivot.unwrap();
        let pivot_in_current = if polarity {
            pivot
        } else {
            (pivot.0 + 1, pivot.1)
        };
        let info = literals.entry(pivot_in_current).or_default();
        if i + 1 > info.last_inclusion {
            info.eliminator = i + 1;
            info.polarity = polarity;
        }
    }
    literals
}

fn find_needed_contractions(literals_info: RapidHashMap<Literal, LiteralInfo>) -> Vec<usize> {
    #[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
    enum Event {
        Elimination,
        LastInclusion,
    }

    let mut events: Vec<_> = literals_info
        .iter()
        .filter(|(_, info)| info.is_crowding)
        .flat_map(|(lit, info)| {
            [
                (*lit, Event::LastInclusion, info.last_inclusion),
                (*lit, Event::Elimination, info.eliminator),
            ]
        })
        .collect();

    // If there are multiple events at the same index, we must process eliminations first
    events.sort_unstable_by(|(_, a_event, a_index), (_, b_event, b_index)| {
        match a_index.cmp(b_index) {
            std::cmp::Ordering::Equal => a_event.cmp(b_event),
            other => other,
        }
    });

    let mut contractions = Vec::new();
    let mut need_to_contract = RapidHashSet::new();
    for (lit, event, index) in events {
        match event {
            Event::LastInclusion => {
                need_to_contract.insert(lit);
            }
            Event::Elimination => {
                if need_to_contract.contains(&lit) {
                    contractions.push(index);
                    need_to_contract.clear();
                }
            }
        }
    }
    contractions
}

fn reorder_premises<'a>(
    literals_info: &RapidHashMap<Literal, LiteralInfo>,
    mut premises: Vec<ResolutionPremise<'a>>,
) -> Vec<ResolutionPremise<'a>> {
    let mut new_order: Vec<usize> = (0..premises.len()).collect();
    let ordered: Vec<(&Literal, &LiteralInfo)> = {
        let mut v: Vec<_> = literals_info.iter().collect();
        v.sort_unstable_by_key(|(_, info)| info.eliminator);
        v
    };
    for (lit, info) in ordered {
        if !info.is_crowding {
            continue;
        }

        let eliminator_lit = (if info.polarity { lit.0 + 1 } else { lit.0 - 1 }, lit.1);
        let eliminator_premise = &premises[new_order[info.eliminator]];

        let min_elimination_of_non_pivot_literal = eliminator_premise
            .clause
            .iter()
            .filter(|&l| *l != eliminator_lit)
            .map(|l| new_order[literals_info[l].eliminator])
            .min();

        let min_last_inclusion_of_crowding_literal = eliminator_premise
            .clause
            .iter()
            .filter(|&l| *l != eliminator_lit && literals_info[l].is_crowding)
            .map(|l| new_order[literals_info[l].last_inclusion])
            .min();

        let max_safe_move = match (
            min_elimination_of_non_pivot_literal,
            min_last_inclusion_of_crowding_literal,
        ) {
            (None, None) => continue,
            (None, Some(a)) | (Some(a), None) => a,
            (Some(a), Some(b)) => std::cmp::min(a, b),
        };

        let elim = new_order[info.eliminator];
        if max_safe_move > elim {
            new_order[elim..max_safe_move].rotate_left(1);
        }
    }

    new_order
        .iter()
        .map(|&i| {
            let p = &mut premises[i];
            ResolutionPremise {
                node: p.node.clone(),
                clause: std::mem::take(&mut p.clause),
                pivot: p.pivot,
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{ProofNodeForest, compare_nodes},
        parser::{self, parse, parse_with_pool},
    };

    #[test]
    fn test_uncrowd_resolution() {
        let problem = "
            (declare-const a Bool)
            (declare-const b Bool)
            (declare-const c Bool)
            (declare-const d Bool)
            (declare-const x Bool)
            (declare-const y Bool)
            (declare-const z Bool)
            (declare-const w Bool)
        ";
        let proof = "
            (step t1 (cl x a b) :rule hole)
            (step t2 (cl (not x) y a c) :rule hole)
            (step t3 (cl (not y) z b) :rule hole)
            (step t4 (cl (not a)) :rule hole)
            (step t5 (cl (not z) c) :rule hole)
            (step t6 (cl d (not b) w) :rule hole)
            (step t7 (cl d (not c)) :rule hole)
            (step t8 (cl (not d)) :rule hole)
            (step t9 (cl w)
                :rule resolution
                :premises (t1 t2 t3 t4 t5 t6 t7 t8)
                :args (x true y true a true z true b true c true d true))
        ";
        let (_, proof, _, mut pool) = parse(
            crate::Input {
                problem: problem.into(),
                proof: proof.into(),
                rare_rules: None,
            },
            parser::Config::new(),
        )
        .unwrap();
        let proof = ProofNodeForest::from_commands(proof.commands)
            .0
            .pop()
            .unwrap();
        let ProofNode::Step(step) = proof.as_ref() else {
            unreachable!();
        };

        let got = uncrowd_resolution(&mut pool, step, true).unwrap();

        let expected = "
            (step t1 (cl x a b) :rule hole)
            (step t2 (cl (not x) y a c) :rule hole)
            (step t3 (cl (not y) z b) :rule hole)
            (step t4 (cl (not a)) :rule hole)
            (step t5 (cl (not z) c) :rule hole)
            (step t6 (cl d (not b) w) :rule hole)
            (step t7 (cl d (not c)) :rule hole)
            (step t8 (cl (not d)) :rule hole)
            (step t9.t1 (cl a b a c z b) :rule resolution :premises (t1 t2 t3)
                :args (x true y true))
            (step t9.t2 (cl a b c z) :rule contraction :premises (t9.t1))
            (step t9.t3 (cl c c d w) :rule resolution :premises (t9.t2 t4 t5 t6)
                :args (a true z true b true))
            (step t9.t4 (cl c d w) :rule contraction :premises (t9.t3))
            (step t9.t5 (cl d w d) :rule resolution :premises (t9.t4 t7) :args (c true))
            (step t9.t6 (cl d w) :rule contraction :premises (t9.t5))
            (step t9 (cl w) :rule resolution :premises (t9.t6 t8) :args (d true))
        ";
        let (_, expected, _) = parse_with_pool(
            crate::Input {
                problem: problem.into(),
                proof: expected.into(),
                rare_rules: None,
            },
            parser::Config::new(),
            &mut pool,
        )
        .unwrap();
        let expected = ProofNodeForest::from_commands(expected.commands)
            .0
            .pop()
            .unwrap();
        assert!(compare_nodes(&expected, &got));
    }
}
