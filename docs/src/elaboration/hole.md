# Hole elaboration
Some steps are too coarse-grained for Carcara to check, and are instead considered holes in the
proof:
- `lia_generic` steps, which are NP-hard to check (see [the checking
  chapter](../checking.md#the-lia_generic-rule))
- `all_simplify` steps, which cvc5 uses for rewrites that it doesn't justify further
- `rare_rewrite` steps, when you don't have the Rare rules they use (see [Checking Rare
  rewrites](../checking/rare.md))

The `hole` elaboration pass attempts to elaborate away these steps, by replacing them with proofs
produced by an external SMT solver. To enable it, pass the solver command and arguments with the
`--smt-solver` option:
```bash
carcara elaborate example.smt2.alethe example.smt2 \
    --smt-solver "cvc5 --proof-format-mode=alethe"
```

If `--smt-solver` isn't given, the pass does nothing, even if included in the elaboration pipeline.

## How the elaboration works
For a step that concludes `(cl l1 ... ln)`, Carcara will construct an SMT-LIB problem that encodes
the negation of the conclusion, that is:
```
(assert (not l1))
...
(assert (not ln))
```

Then, it will send this problem to the given solver, expecting an `unsat` result. If the solver is
able to refute the problem and produce an Alethe proof, this proof will be inserted in place of the
original step, as a subproof.

### Example
Consider this SMT-LIB problem:
```
(set-logic QF_LIA)
(declare-const x Int)
(assert (< x 0))
(assert (> x 0))
```
and this Alethe proof:
```
(assume h1 (< x 0))
(assume h2 (> x 0))
(step t1 (cl (not (< x 0)) (not (> x 0))) :rule lia_generic)
(step t2 (cl) :rule resolution :premises (t1 h1 h2))
```

Step `t1` uses the `lia_generic` rule, so, if the `hole` elaboration pass is enabled, Carcara will
try to elaborate this step. To do so, Carcara will construct the following problem, and send it to
the configured solver:
```
(set-option :produce-proofs true)
(set-logic QF_LIA)
(declare-fun x () Int)
(assert (not (not (< x 0))))
(assert (not (not (> x 0))))
(check-sat)
(get-proof)
(exit)
```

Suppose the solver answers with:
```
unsat
(assume a0 (not (not (< x 0))))
(assume a1 (not (not (> x 0))))
(step t1 (cl (not (< x 0)) (not (> x 0))) :rule la_generic :args (1 1))
(step t2 (cl) :rule resolution :premises (t1 a0 a1))
```

Then, this proof will be inserted into the original proof in place of step `t1`, resulting in the
following final proof:
```
(assume h1 (< x 0))
(assume h2 (> x 0))
(anchor :step t1.t1)
(assume t1.t1.a0 (not (not (< x 0))))
(assume t1.t1.a1 (not (not (> x 0))))
(step t1.t1.t1 (cl (not (< x 0)) (not (> x 0))) :rule la_generic :args (1 1))
(step t1.t1.t2 (cl) :rule resolution :premises (t1.t1.t1 t1.t1.a0 t1.t1.a1))
(step t1.t1 (cl (not (not (not (< x 0)))) (not (not (not (> x 0)))) false)
    :rule subproof :discharge (t1.t1.a0 t1.t1.a1))
(step t1.t2 (cl (not (not (not (not (< x 0))))) (not (< x 0))) :rule not_not)
(step t1.t3 (cl (not (not (not (not (> x 0))))) (not (> x 0))) :rule not_not)
(step t1.t4 (cl (not false)) :rule false)
(step t1 (cl (not (< x 0)) (not (> x 0)))
    :rule resolution :premises (t1.t1 t1.t2 t1.t3 t1.t4))
(step t2 (cl) :rule resolution :premises (t1 h1 h2))
```

Now, the proof returned by the solver became the subproof `t1.t1`. Steps `t1.t2` to `t1.t5` were
added to transform this subproof's conclusion into the conclusion of the original step, such that
`t1`'s conclusion is unchanged.

## Choosing a solver
Any solver that reads SMT-LIB from its standard input and can print Alethe proofs can be used, such
as cvc5 or veriT. Carcara splits the `--smt-solver` value on whitespace, so the command can include
options for the solver. When parsing the proof returned by the solver, Carcara will enable the
`--expand-let-bindings` and `--allow-int-real-subtyping` options.
