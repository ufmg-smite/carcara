# Non-standard extensions
Besides the features and rules in the [Alethe
specification](https://alethe-proofs.github.io/specification.pdf), Carcara implements a series of
experimental extensions. Most of these were added either to
- extend compatibility with extensions that cvc5 uses,
- permissively handle quirks in how veriT or cvc5 produce proofs,
- keep backwards-compatibility with older versions of SMT-LIB,
- or help research projects that use the format.

## Syntax and term language
- `lambda` terms and function (`->`) sorts.
- Unary `and`/`or`/`xor` (disabled by the `-s`/`--strict-parsing` flag).
- Old anchor argument syntax, that is `(:= x t)` without a sort hint for `x` (disabled by the
`-s`/`--strict-parsing` flag).
- Mixing `Int` and `Real` sorts
   - Generally allowed with the `--allow-int-real-subtyping` flag.
   - The `<`, `>`, `<=` and `>=` operators always accept mixed arguments, even without the flag.
- An `assume` command after a `step` command in the top level is allowed with a warning.
- A leading `unsat` is implicitly removed when parsing a proof file.
- If the `--allow-higher-order-indexed-ops` flag is passed, indexed operators can be used with
"higher-order" syntax, namely `(<op> <op_args>... <args>...)`.
- If the `--allow-legacy-tester-syntax` flag is passed, the old (SMT-LIB versions < 2.6) syntax for
datatype testers is allowed, namely `is-cons` instead of `(_ is cons)`.

## Operators and sorts from cvc5's SMT-LIB extensions
- Sets and relations:
  - `Set`, `Relation`, and `Tuple` sorts
  - `set.*`, `rel.*`, and `tuple` operators
- Transcendental numbers operators: `real.pi`, `exp`, `sin`, etc
- Integer operators: `int.pow2`, `int.log2`, and `int.ispow2`
- String operators: `str.indexof_re`, `str.rev`, `str.to_lower`, `str.to_upper`, and `str.update`
- Bit-vector if-then-else operator, `bvite`

## Other operators not in the specification
`@pbbterm` and `@int_of`

## Rules not in the specification
### Arrays
`arrays_ext`, `arrays_idx`, `arrays_row`, `arrays_row_contra`

### Strings and regular expressions
`concat_eq`, `concat_unify`, `concat_conflict`, `concat_csplit_prefix`, `concat_csplit_suffix`,
`concat_split_prefix`, `concat_split_suffix`, `concat_lprop_prefix`, `concat_lprop_suffix`,
`concat_cprop_prefix`, `concat_cprop_suffix`, `string_decompose`, `string_length_non_empty`,
`string_length_pos`, `re_inter`, `re_kleene_star_unfold_pos`, `re_concat_unfold_pos`,
`re_unfold_neg`, `re_unfold_neg_concat_fixed_prefix`, `re_unfold_neg_concat_fixed_suffix`

### Pseudo-boolean blasting and cutting planes
`pbblast_bveq`, `pbblast_bvult`, `pbblast_bvugt`, `pbblast_bvuge`, `pbblast_bvule`, `pbblast_bvslt`,
`pbblast_bvsgt`, `pbblast_bvsge`, `pbblast_bvsle`, `pbblast_pbbvar`, `pbblast_pbbconst`,
`pbblast_bvxor`, `pbblast_bvand`, `pbblast_bvxor_ith_bit`, `pbblast_bvand_ith_bit`, `cp_addition`,
`cp_multiplication`, `cp_division`, `cp_saturation`, `cp_literal`, `cp_normalize`

### cvc5 specific rules
Bit-blasting: `bitblast_ashr`, `bitblast_comp`, `bitblast_const`, `bitblast_lshr`,
`bitblast_shl`, `bitblast_udiv`, `bitblast_urem`, `bitblast_var`, `bv_bitwise_slicing`

Arithmetic: `la_mult_sign`, `la_mult_abs_comparison`, `div_intro`, `to_int_intro`, `log2_intro`,
`poly_simp`, `poly_simp_rel`

Others: `eq_mp`, `evaluate`, `beta_equiv`, `ho_cong`

### Other experimental rules
`bounded_farkas`, `mod_simplify`
