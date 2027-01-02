# A solution of Erdős’s four questions on irreducible covering sets

## Abstract

Erdős (1980) asked four questions about irreducible covering sets, the finite sets of distinct moduli that admit a covering of the integers but lose this property when any modulus is deleted, even if all residues may be reassigned (Erdős Problem #1189). He asked how many such sets of size $k$ there are, how small and how large their greatest modulus can be, whether infinitely many integers have their divisors greater than one forming such a set, and how large their reciprocal sum can be. We answer all four, recovering Sun's positive answer to the third. For sets of size $k$, the least possible greatest modulus is asymptotic to $k/(1-\log 2)$, improving Pickhardt's bound $O(k\log^2 k)$, and the maximum reciprocal sum is asymptotic to $(3/2-\log 2)\log k$, attaining Öztürk's upper constant. The same constant holds when a bound on the moduli replaces the size. A finite recurrence enumerates the sets and computes their extrema exactly. We classify the sets attaining the greatest possible modulus. We estimate the logarithm of the number of sets of size $k$ to within $O(k\log k)$ by an explicit sum over prime powers, and find its asymptotic at each fixed interior density under a bound on the moduli. The proofs use the fact that congruences can force a digit of every integer escaping them, so later congruences can inspect this digit without losing any of those integers. All 24 numbered results and the four statements of Erdős Problem #1189 in Formal Conjectures have been formally verified in Lean.

**Lean:** [Code](./) · **Paper:** [Hexagon](https://hexagonmath.org/2701.01568v1)

## Original problem sources

[Erdős Problem #1189](https://www.erdosproblems.com/1189); the [pinned Formal Conjectures statements](https://github.com/google-deepmind/formal-conjectures/blob/4888f1467af0660082df51a44b7b6254f681ac4f/FormalConjectures/ErdosProblems/1189.lean).

## Palomar status

Not yet registered; official Comparator not run. The complete stock Lean and exact statement/axiom gate passed.

All **24 numbered results** are represented in the proof-owner closure.

| Manuscript result | Lean theorem(s) |
|---|---|
| Theorem 1.2, exact recurrence, enumeration and extremal readbacks | `recurrenceModuli_spec`, `recurrenceModuli_witness`, `irreducibleRoster_spec`, `qPolynomial_apply`, `qPolynomial_support`, `exact_polynomial_readback`, `irreducibleRoster_nonempty`, `enumeratedm_spec`, `enumeratedM_spec`, `enumeratedR_spec` |
| Theorem 1.3, maximum modulus and number of equality cases | `maximum_theorem`, `maximumSets_card` |
| Lemma 2.1, local escape inequality and equality case | `local_hall`, `local_equality_singleton` |
| Lemma 2.2, contraction | `contract_irreducible_iff` |
| Lemma 2.3, extension | `extend_irreducible` |
| Theorem 3.1, two-prime equality classification | `classification_unique` |
| Lemma 5.1, availability and fixed-size upper bound | `availableModuli_card_error`, `availableModuli_mass_error`, `enumeratedR_upper` |
| Lemma 4.1, short-trace grouping | `short_trace_group_cutoff`, `short_trace_group_integer`, `short_trace_record` |
| Lemma 6.2, surviving codeword bijection | `actual_bin_bijection`, `actual_bin_allowed_code_roster` |
| Lemma 6.3, small-bin reservation probability | `actual_small_bin_sample`, `small_bin_sample_probability_bounds`, `small_bin_sample_unique_prime`, with normalized product mass |
| Lemma 8.1, divisor supply | `divisor_supply_eventually` |
| Lemma 4.2, actual packing bound | `pack_lemma_moduli` |
| Theorem 10.2, tight reciprocal expansion, both formulas | `tight_reciprocal_first_formula`, `tight_reciprocal_second_formula` |
| Lemma 8.2, physical exact-size adjustment | `physical_gap_adjustment` |
| Proposition 10.3, uniform slack bound and near-maximal asymptotic | `slack_reciprocal_uniform`, `slack_near_maximum` |
| Theorem 1.1, sharp extrema and simultaneous construction | `manuscript_main`, `simultaneous_main_witness` |
| Theorem 1.4, area formula and asymptotic count | `area_count_error`, `primeArea_asymptotic`, `enumeratedI_log_equivalent` |
| Lemma 5.2, literal full supply | `manuscript_supply` |
| Proposition 6.1, control irreducibility | `construction_rows_irreducible`, `manuscript_control_irreducible_eventually` |
| Lemma 7.1, common good sample and forced active/free rows | `control_moment_scalar_bounds`, `actual_common_good_sample`, `physical_active_free`, `physical_root_requires_active` |
| Lemma 7.2, actual physical slots and retained controls | `physical_slots_induction`, `physical_control_retained_univ` |
| Theorem 9.1, ordinary and high-weight fixed-density count | `cutoff_density_equivalent`, `cutoff_density_high_equivalent` |
| Corollary 9.2, partition limits and exponential concentration | `cutoff_partition_polynomial`, `cutoff_partition_high`, `cutoff_concentration`, `cutoff_concentration_high`, `cutoff_variable_size_count` |
| Proposition 10.1, divisor relaxation | `manuscript_divisor_relaxation` |

Additional statements: `irreducible_primePowerCost` (Simpson's cost inequality), `infinite_irreducible_divisor_family` (the divisor question), `cutoffPolynomial_at_max` and `cutoffPolynomial_missing_count` (the cutoff identities).

Actual exact fixed-cutoff reciprocal maximum: `enumeratedCutoffR_spec`, with `cutoffRoster_nonempty`.

### Exact original problem statements

All four direct [Formal Conjectures #1189 statements](https://github.com/google-deepmind/formal-conjectures/blob/4888f1467af0660082df51a44b7b6254f681ac4f/FormalConjectures/ErdosProblems/1189.lean) are proved, with the exact literal upstream covering sets, finite set cardinal and actual extrema definitions (Apache-2.0 attribution). The combined theorem is `Erdos1189.erdos_1189`; its four direct components are `erdos_1189.parts.i`–`iv`. Part ii gives the exact minimum by the recurrence and exact maximum in closed form. Part iii includes the sharper leading constant (`official_sharp_reciprocal`); its previously known order result was [formalized in Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000013&version=1). Part iv was previously credited to Sun and independently [formalized in Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000053&version=1). This is not a new claim of priority for these previously known results.

## Local verification

All names are in namespace `Erdos1189`. The 389-module proof-owner closure was individually checked by bounded stock Lean. The final independent modular Challenge (five statement-only modules and root) check passed with exactly 72 intentional theorem-body placeholders. The five whitespace-only normalized proof modules were rechecked on the exact released source. The strict integrated aggregate and Solution passed. All 72 source-level printed declaration types matched exactly; the preceding 46-name proof closures remain byte-identical and all 26 new named proofs use only the permitted standard axioms. Challenge and its five statement-only modules contain exactly 72 intentional theorem-body placeholders. Solution imports actual proofs without importing Challenge. The official Comparator has not been run.

Verification used bounded stock Lean on the pinned toolchain: `lean -M2400 -j1 -DwarningAsError=true -DElab.async=false` on each proof owner and strict solution; independent standalone Challenge and source-level `#check` / `#print axioms` checks. Toolchain: Lean `v4.37.1`; Mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The allowed standard axioms are recorded in `comparator.json`. No native binary artifacts, verification receipts, logs or checkpoints are included.
