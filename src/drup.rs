use crate::ast::{Rc, Term, build_term, match_term, pool::Pool};
use indexmap::IndexSet;
use std::{
    borrow::{Borrow, BorrowMut},
    collections::{HashMap, hash_map::DefaultHasher},
    hash::{Hash, Hasher},
};
use thiserror::Error;

type Literal = (bool, Rc<Term>);

#[derive(Debug)]
pub enum Implied<T, X> {
    Pivot(T, X),
    Bottom(X),
    NotUnsat(),
}
// A RUP Addition is a vector of the clause plus the unit clause and the hash of the clause
pub type RupAddition = Vec<(IndexSet<Literal>, Option<Literal>, u64)>;

//This enum is used to bookkeeping the action performed by a reverse unit propagation
#[expect(dead_code)]
pub enum DRupProofAction {
    RupStory(IndexSet<Literal>, RupAddition),
    Delete(Rc<Term>),
}

pub type DRupStory = Vec<DRupProofAction>;

#[derive(Debug, Error)]
pub enum DrupFormatError {
    #[error("couldn't find conclusion term in the premise clauses")]
    NoConclusionInPremise,

    #[error(
        "couldn't elaborate drup because bottom wasn't derived from the premises and the argument"
    )]
    NoFinalBottomInDrup,

    #[error("the clause isn't in RAT format")]
    NotInRatFormat,

    #[error("expected a clause or a clause deletion as argument, got '{0}'")]
    InvalidArgument(Rc<Term>),
}

pub fn hash_term<T: Borrow<Rc<Term>>>(pool: &mut Pool, term: T) -> u64 {
    let term: Rc<Term> = {
        let (p, regular_term): (bool, &Rc<Term>) =
            term.borrow().remove_all_negations_with_polarity();
        if p {
            regular_term.clone()
        } else {
            build_term!(pool, (not { (*regular_term).clone() }))
        }
    };

    let mut s = DefaultHasher::new();
    term.hash(&mut s);
    s.finish()
}

// This function search for a unit clause by using the two literals in the pair associated in each indexset
// additionally clauses is mutable since this function also fix the two watched literal whenever a new unit clause is propagated
fn get_implied_clause(
    clauses: &mut Vec<(
        (Option<Literal>, Option<Literal>),
        (&IndexSet<Literal>, u64),
    )>,
    env: &HashMap<Literal, bool>,
) -> Implied<Literal, (IndexSet<Literal>, u64)> {
    if clauses.is_empty() {
        return Implied::NotUnsat();
    }

    for (schema, (lits, key)) in clauses {
        let lits: &IndexSet<Literal> = lits;
        match schema {
            (None, None) => return Implied::Bottom(((*lits).clone(), *key)),

            (Some((b, t)), None) | (None, Some((b, t))) => match env.get(&(*b, (*t).clone())) {
                Some(false) => {
                    assert_eq!(lits.len(), 1);
                    return Implied::Bottom(((*lits).clone(), *key));
                }
                Some(true) => continue,
                None => {
                    assert_eq!(lits.len(), 1);
                    return Implied::Pivot((*b, (*t).clone()), ((*lits).clone(), *key));
                }
            },

            (Some((b, t)), Some((b0, t0))) => {
                match (env.get(&(*b, (*t).clone())), env.get(&(*b0, (*t0).clone()))) {
                    (Some(true), _) => continue,
                    (_, Some(true)) => continue,
                    (None, None) => continue,
                    (_, _) => {
                        let mut unset_literal = None;
                        let mut not_unit = false;

                        for (b1, t1) in lits {
                            let assign_state = env.get(&(*b1, (*t1).clone()));

                            match assign_state {
                                None => {
                                    let literal = Some((*b1, (*t1).clone()));
                                    if schema.0 != literal && schema.1 != literal {
                                        if schema.0.is_some() {
                                            schema.0 = literal;
                                        } else if schema.1.is_some() {
                                            schema.1 = literal;
                                        }
                                    }

                                    if unset_literal.is_some() {
                                        not_unit = true;
                                        continue;
                                    }

                                    unset_literal = Some((b1, (*t1).clone()));
                                }
                                Some(true) => {
                                    // Set the true clause as a watched literal to avoid searching O(n) in this "deleted" clause
                                    let literal = Some((*b1, (*t1).clone()));
                                    if schema.0 != literal && schema.1 != literal {
                                        if schema.0.is_some() {
                                            schema.0 = literal;
                                        } else if schema.1.is_some() {
                                            schema.1 = literal;
                                        }
                                    }

                                    not_unit = true;
                                    continue;
                                }
                                Some(false) => (),
                            }
                        }

                        if not_unit {
                            continue;
                        }

                        return match unset_literal {
                            Some((p, polarity)) => {
                                Implied::Pivot((*p, polarity.clone()), ((*lits).clone(), *key))
                            }
                            _ => Implied::Bottom(((*lits).clone(), *key)),
                        };
                    }
                }
            }
        }
    }
    Implied::NotUnsat()
}

// Perform *only* rup (reverse unit propagation) in a set of clauses and a "goal", here the goal is the implied clause by
// F /\ ~ C |- \bottom
fn rup(
    pool: &mut Pool,
    drup_clauses: &HashMap<u64, IndexSet<Literal>>,
    goal: &[Rc<Term>],
) -> Option<RupAddition> {
    let mut unit_story: RupAddition = vec![];

    let mut env: HashMap<Literal, bool> = HashMap::new();

    let mut goal_clauses = Vec::with_capacity(goal.len());
    for term in goal {
        let (p, regular_term) = term.remove_all_negations_with_polarity();
        let mut clause: IndexSet<Literal> = IndexSet::new();
        clause.insert((!p, regular_term.clone()));
        goal_clauses.push(((!p, regular_term.clone()), clause, hash_term(pool, term)));
    }

    // Only the watched literals are copied, since they are updated during propagation. The clauses
    // themselves are borrowed
    let mut clauses: Vec<_> = goal_clauses
        .iter()
        .map(|(literal, clause, key)| ((Some(literal.clone()), None), (clause, *key)))
        .collect();
    for (key, clause) in drup_clauses {
        let mut watched_literals = clause.iter().take(2);
        let watched = (
            watched_literals.next().map(|v| (v.0, v.1.clone())),
            watched_literals.next().map(|v| (v.0, v.1.clone())),
        );
        clauses.push((watched, (clause, *key)));
    }

    loop {
        let unit = get_implied_clause(clauses.borrow_mut(), env.borrow());

        match unit {
            Implied::Bottom(clause) => {
                unit_story.push((clause.0, None, clause.1));
                return Some(unit_story);
            }
            Implied::Pivot(literal, clause) => {
                env.insert(literal.clone(), true);
                let negated_literal = (!literal.0, literal.1.clone());
                env.insert(negated_literal.clone(), false);
                unit_story.push((clause.0, Some((literal.0, literal.1)), clause.1));
            }
            Implied::NotUnsat() => return None,
        }
    }
}

// This implements the rule for drup checking, by using a chain of goals that calls RUP, check_rat is optional in case if you
// want to check also for RAT format
pub fn check_drup(
    pool: &mut Pool,
    conclusion: Rc<Term>,
    premises: &[Rc<Term>],
    args: &[Rc<Term>],
    check_rat: bool,
) -> Result<DRupStory, DrupFormatError> {
    let mut premises: HashMap<u64, _> = premises
        .iter()
        .map(|p| {
            let mut indexset = IndexSet::new();
            let terms = if let Some(terms) = match_term!((cl ...) = p) {
                terms.to_vec()
            } else {
                vec![(*p).clone()]
            };
            for term in terms {
                let (polarity, new_term) = term.remove_all_negations_with_polarity();
                indexset.insert((polarity, (*new_term).clone()));
            }
            (hash_term(pool, p), indexset)
        })
        .collect();

    let mut drup_history: DRupStory = vec![];
    for t in args {
        if let Some(terms) = match_term!((delete (cl ...)) = &t) {
            let clause_term = build_term!(pool, (cl[terms.to_vec()]));
            premises.remove(&hash_term(pool, &clause_term));
            drup_history.push(DRupProofAction::Delete(clause_term));
            continue;
        }

        let Some(terms) = match_term!((cl ...) = &t) else {
            return Err(DrupFormatError::InvalidArgument(t.clone()));
        };
        let mut unit_history = rup(pool, premises.borrow(), terms);
        if unit_history.is_none() && !terms.is_empty() && check_rat {
            unit_history = check_drat(pool, premises.borrow(), terms);
        }

        if unit_history.is_none() {
            return if check_rat {
                Err(DrupFormatError::NotInRatFormat)
            } else {
                Err(DrupFormatError::NoFinalBottomInDrup)
            };
        }

        let terms_indexed_set = terms
            .iter()
            .map(|term| {
                let (p, term) = Rc::remove_all_negations_with_polarity(term);
                (p, term.clone())
            })
            .collect::<IndexSet<_>>();

        drup_history.push(DRupProofAction::RupStory(
            terms_indexed_set.clone(),
            unit_history.unwrap(),
        ));

        premises.insert(hash_term(pool, t), terms_indexed_set);
    }

    if !premises.contains_key(&hash_term(pool, conclusion)) {
        return Err(DrupFormatError::NoConclusionInPremise);
    }

    Ok(drup_history)
}

// Checks RAT, essentially rat is equivalent to RUP plus a blocked clause
// (eg. given a clause C \/ p, we look for RUP in every D \/ ~ p in the set clause)
pub fn check_drat(
    pool: &mut Pool,
    drup_clauses: &HashMap<u64, IndexSet<Literal>>,
    goal: &[Rc<Term>],
) -> Option<RupAddition> {
    let pivot = &goal[0];
    let mut unit_history = vec![];
    for clause in drup_clauses.values() {
        let (p, regular_term) = pivot.remove_all_negations_with_polarity();
        let negated_pivot = (!p, regular_term.clone());

        if clause.contains(&negated_pivot) {
            let mut resolvent = clause.clone();
            resolvent.swap_remove(&negated_pivot);
            let mut resolvent = resolvent
                .iter()
                .map(|(p, literal)| {
                    if *p {
                        literal.clone()
                    } else {
                        build_term!(pool, (not { (*literal).clone() }))
                    }
                })
                .collect::<Vec<_>>();

            resolvent.append(&mut goal[1..].to_vec());
            if let Some(history) = rup(pool, drup_clauses, resolvent.borrow()) {
                unit_history.extend_from_slice(&history);
                continue;
            }
            return None;
        }
    }

    Some(unit_history)
}
