//! This module implements `ProofIter`, an iterator that recursively iterates over the proof
//! commands in a proof.

use super::*;

/// An iterator over the proof commands in a proof.
///
/// This struct traverses the proof recursively, yielding all proof commands in order. When
/// encountering a subproof, the iterator first yields the `ProofCommand::Subproof`, and then
/// iterates through the subproofs commands.
///
/// This struct is created by the [`iter`](Proof::iter) method on proofs.
///
/// # Examples
///
/// ```
/// # use carcara::*;
/// # fn main() -> CarcaraResult<()> {
/// let proof = "
///     (assume h1 (forall ((x Int)) (> x 0)))
///     (assume h2 (not (forall ((y Int)) (> y 0))))
///     (anchor :step t3 :args ((y Int) (:= (x Int) y)))
///     (step t3.t1 (cl (= x y)) :rule refl)
///     (step t3.t2 (cl (= (> x 0) (> y 0))) :rule cong :premises (t3.t1))
///     (step t3 (cl (= (forall ((x Int)) (> x 0)) (forall ((y Int)) (> y 0)))) :rule bind)
///     (step t4 (cl (not (forall ((x Int)) (> x 0))) (forall ((y Int)) (> y 0)))
///         :rule equiv1 :premises (t3))
///     (step t5 (cl) :rule resolution :premises (t4 h1 h2))
/// ";
/// let input = Input { problem: "".into(), proof: proof.into(), rare_rules: None };
/// let (_, proof, _, _) = parser::parse(input, parser::Config::new())?;
/// let ids: Vec<_> = proof.iter().map(|c| c.id()).collect();
/// assert_eq!(ids, ["h1", "h2", "t3", "t3.t1", "t3.t2", "t3", "t4", "t5"]);
/// # Ok(())
/// # }
/// ```
pub struct ProofIter<'a> {
    stack: Vec<Frame<'a>>,
}

struct Frame<'a> {
    pos: usize,
    commands: &'a [ProofCommand],
    assumptions: &'a [ProofCommand],
}

impl<'a> ProofIter<'a> {
    /// Constructs a new `ProofIter`, given a slice of proof commands.
    pub fn new(commands: &'a [ProofCommand]) -> Self {
        Self::new_at_position(commands, 0)
    }

    /// Constructs a new `ProofIter`, starting at the given index.
    pub fn new_at_position(commands: &'a [ProofCommand], pos: usize) -> Self {
        let frame = Frame { pos, commands, assumptions: &[] };
        Self { stack: vec![frame] }
    }

    /// Returns the current nesting depth of the iterator, or more precisely, the nesting depth of
    /// the last command that was returned. This depth starts at zero, for commands in the root
    /// proof.
    pub fn depth(&self) -> usize {
        self.stack.len() - 1
    }

    /// Returns `true` if the iterator is currently in a subproof, that is, if its depth is greater
    /// than zero.
    pub fn is_in_subproof(&self) -> bool {
        self.depth() > 0
    }

    /// Returns a slice to the commands of the inner-most open subproof.
    pub fn current_subproof(&self) -> Option<&[ProofCommand]> {
        self.is_in_subproof()
            .then(|| self.stack.last().unwrap().commands)
    }

    /// Returns a slice to the local assumptions of the inner-most open subproof.
    pub fn current_local_assumptions(&self) -> Option<&[ProofCommand]> {
        self.is_in_subproof()
            .then(|| self.stack.last().unwrap().assumptions)
    }

    /// Returns `true` if the last command that was returned was the end step of the current
    /// subproof.
    pub fn is_end_step(&self) -> bool {
        self.is_in_subproof() && {
            let frame = self.stack.last().unwrap();
            frame.pos == frame.commands.len()
        }
    }

    /// Returns the command referenced by a premise index of the form (depth, index in subproof).
    /// This method may panic if the premise index does not refer to a valid command.
    pub fn get_premise(&self, (depth, index): (usize, usize)) -> &ProofCommand {
        &self.stack[depth].commands[index]
    }
}

impl<'a> Iterator for ProofIter<'a> {
    type Item = &'a ProofCommand;

    fn next(&mut self) -> Option<Self::Item> {
        let frame = self.stack.last_mut()?;
        if frame.pos == frame.commands.len() {
            if self.is_in_subproof() {
                self.stack.pop();
                self.next()
            } else {
                None
            }
        } else {
            frame.pos += 1;
            let command = &frame.commands[frame.pos - 1];
            if let ProofCommand::Subproof(subproof) = command {
                // TODO: this a bit of a hacky way to slice the local assumptions, since it requires
                // rescanning the commands array. it could instead be done in the parser and stored
                // in the AST
                let first_step_index = subproof
                    .commands
                    .iter()
                    .position(|c| !c.is_assume())
                    .unwrap();
                let new_frame = Frame {
                    pos: 0,
                    commands: &subproof.commands,
                    assumptions: &subproof.commands[..first_step_index],
                };
                self.stack.push(new_frame);
            }
            Some(command)
        }
    }
}
