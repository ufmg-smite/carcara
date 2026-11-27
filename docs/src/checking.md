# Checking proofs with Carcara
To check a proof file with Carcara, use the `check` command, passing both the proof file and the
original SMT-LIB problem file:
```
carcara check example.smt2.alethe example.smt2
```

If the problem filename is exactly the proof filename minus `.alethe`, you can omit it, and Carcara
will infer it:
```
carcara check example.smt2.alethe
```

When checking a proof, Carcara will report one of three outcomes:
- `valid`: The proof was fully checked, and no errors were found.
- `invalid`: An error was found in part of the proof; an error message will have been printed.
- `holey`: No errors were found, but the proof contained one or more "holes". These can be either
explicit applications of the `hole` rule, or steps that use an unknown or unsupported rule.

See `carcara check --help` for a full list of options.

## Bypassing checking for specific rules
If you want Carcara to skip checking for specific rules, you can use the `--allowed-rules` option,
for example:
```
carcara check example.smt2.alethe --allowed-rules foo bar
```
With this option, Carcara will skip steps that use any of the given rules. These steps are not
considered holes, so a proof that uses allowed rules may still be reported as `valid`.

By default, Carcara returns a checking error when encountering a rule it does not recognize.
If instead you want to ignore all such rules, you can use the `--ignore-unknown-rules`/`-i` flag.
Unlike `--allowed-rules`, if a proof uses a rule that is ignored by `--ignore-unknown-rules`, it
will be reported as `holey`.

## The `lia_generic` rule
Carcara does not check steps that use the `lia_generic` rule. This is an extremely coarse-grained
rule from the Alethe format, and is in general NP-hard to check. If you need to validate proofs
that contain this rule, you can use Carcara's proof elaboration to call an external tool that can
elaborate these steps into a series of easier-to-check steps. For more details, see [the proof
elaboration chapter](elaboration/hole.md).

## Parallel checking
Using the `--num-threads`/`-u` option, you can control how many concurrent threads Carcara will use
to check the proof. If the given value is greater than 1, Carcara will check the proof's top-level
commands in parallel, distributing them between that many worker threads (commands inside a
subproof are checked together, as a single unit). Each worker uses its own private pool of terms
that shares the parsed terms with the other workers, so no synchronization is needed between them.
Note that proof parsing, which is oftentimes a bottleneck in Carcara, will still be sequential.
