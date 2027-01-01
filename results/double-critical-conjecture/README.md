# Universality of double-critical graphs: a disproof of the Erdős–Lovász Tihany conjecture

## Abstract

The double-critical graph conjecture of Erdős and Lovász asserts that every connected double-critical graph is complete. We construct noncomplete double-critical graphs for every sufficiently large chromatic number, disproving the conjecture. For every $k\ge 10\cdot2^{100}\cdot3^{95}+1$, our examples are connected $k$-chromatic graphs in which deleting the ends of any edge saves two colors. This disproves the Erdős–Lovász Tihany conjecture (Erdős Problem 628), already in the $(2,k-1)$ case. Our conclusion conflicts with the affirmative assertion of Dharmarajan and Ramachandran. Both main theorem statements were formally verified in Lean using the revised construction. The counterexamples arise from a universality theorem. Given a finite graph $H$, choose a family of cliques closed under subsets and containing every singleton. We embed $H$ as an induced subgraph of a double-critical graph so that deleting any set $X$ of its vertices saves the smaller of $\chi(H[X])$ and one plus the largest size of a chosen clique in $X$. The proof separates the two terms. A family of partitions realizes the chosen clique sizes as chromatic losses. One additional stable set then increases every loss by one wherever the chromatic bound allows it. The same operation makes all edges double-critical, including the edges it creates.

**Lean:** [Code](./) · **Paper:** [Hexagon V2](https://hexagonmath.org/2612.10134v2), [V1 (predecessor)](https://hexagonmath.org/2612.10134v1)

## Revised V2 verification

**Revised title:** Universality of double-critical graphs: a disproof of the Erdős–Lovász Tihany conjecture.

All theorem, lemma, proposition, and corollary statements in the revised manuscript have been verified in Lean, including both main theorems and the explicit split characterization. The revised manuscript is published as [Hexagon 2612.10134v2](https://hexagonmath.org/2612.10134v2); V1 is the published predecessor.

The revised theorem constructs connected noncomplete double-critical graphs for every chromatic number $k$ at least $10\cdot 2^{100}\cdot 3^{95}+1<2^{254}$, including the stated universal-vertex conclusions at the threshold and one above it. The marked universality theorem proves the prescribed chromatic losses simultaneously for every subset of the induced marked graph, with the stated degree and clique-minor conditions. The same revised construction gives the explicit interior Tihany split conclusion.

**Lean:** [V2 entry point](DoubleCriticalV2.lean), [V2 proof modules](DoubleCriticalV2/) · **Paper:** [Hexagon V2](https://hexagonmath.org/2612.10134v2), [V1 (predecessor)](https://hexagonmath.org/2612.10134v1)

### Revised local verification

The verified revised dependency closure contains exactly 206 existing V1 modules and 68 V2 modules, plus the independent import-only entry point `DoubleCriticalV2.lean`. All existing V1 and V2 mathematical proof sources and the explicit V1 and V2 library targets remain unchanged. The default Lake targets are the independent `Challenge` and proved `Solution`.

All 274 dependencies and the exact revised root compiled successfully in the pinned cloud Lean 4.37.1 environment, with Mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, serial `-j1`, `-M2400`, `-DElab.async=false`, and warnings treated as errors. The actual headline and numbered audits and the audit through the compiled root import all exited 0. All 19 distinct named declarations in the numbered audit use only `propext`, `Classical.choice`, and `Quot.sound`.

The exact verified root source SHA-256 is `68c629edbada1921e0f91b47bc47a418d6215233dd32d2baa1686bbeb00966c7`. The numbered and root-import audit outputs are identical (SHA-256 `b6ef7890568950f5c0208191d248caabf835478445461e46dcf1460885635433`).

Reproduce using the pinned toolchain and Lake manifest:

```sh
lake build Challenge Solution
# The original proof roots remain available:
lake build DoubleCriticalV2
lake build DoubleCriticalVerifiedV1
```

The exact direct Lean dependency/root build and named checks passed. A fresh Lake build from this revised packaging has not been rerun. The following named declarations can be independently checked with `#print axioms` after importing `DoubleCriticalV2`:

- `DoubleCritical.cone_complete_iff`
- `DoubleCritical.doubleCritical_cone_iff`
- `DoubleCritical.theorem83_optimal_class_split`
- `DoubleCritical.lemma93_request_neighborhoods`
- `DoubleCritical.strongly_connected_arrows_exclude_requests`
- `DoubleCritical.proposition92_every_graph`
- `DoubleCritical.proposition92_request_characterization`
- `DoubleCritical.lemma81_loss_join_split`
- `DoubleCritical.V2.direct_simultaneous_extension_theorem`
- `DoubleCritical.SpecialForms.direct96_main_and_split`
- `DoubleCritical.SpecialForms.direct96_main_counterexample`
- `DoubleCritical.V2.direct96_headline_split`
- `DoubleCritical.SpecialForms.direct_double_critical_universality`
- `DoubleCriticalV2.direct_kStar_lt_two_pow_254`
- `DoubleCritical.FixedPointRequests.theorem81_direct_fixedpoint_extension_maxima`
- `DoubleCriticalV2.lemma41`
- `DoubleCriticalV2.lemma42`
- `DoubleCritical.V2.Parity.occurrence_selector_exists`
- `DoubleCritical.V2.Parity.parity_reporting_exists`

## Palomar status

The [Challenge](Challenge.lean) contains four independent exact statement heads, using only stock Mathlib imports. The [Solution](Solution.lean) imports the verified mathematical library and the identical statement definitions, not the Challenge. It proves the declarations in [comparator.json](comparator.json):

- `TihanyPublished.direct96_main_counterexample`
- `TihanyPublished.direct_double_critical_universality`
- `TihanyPublished.direct96_main_and_split`
- `TihanyPublished.direct_kStar_lt_two_pow_254`

The exact Challenge and Solution were checked separately; their four printed theorem types with explicit arguments and universes matched byte-for-byte. All four Solution declarations passed the native named-axiom audit using only standard Lean axioms. The printed types were checked without importing both independent interfaces into the same environment. The Solution contains no placeholders. The Challenge's four expected placeholder warnings are not proof claims. A fresh standalone Lake build and official Comparator remain pending.

No generated audit files, compiled artifacts, private logs, manuscript drafts or GitHub Actions workflows are included in the revised release.

## Original problem sources

- P. Erdős, [Problems, Problem 2](https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1), in P. Erdős and G. Katona (eds.), *Theory of Graphs*, proceedings of the 1966 Tihany colloquium, Academic Press, 1968, p. 361.
- K.-i. Kawarabayashi, A. S. Pedersen and B. Toft, [Double-critical graphs and complete minors](https://doi.org/10.37236/359), *Electronic Journal of Combinatorics* 17 (2010), R87.

## Historical V1 verification scope

The original release verified the main counterexample (Theorem 1.1), prescribed-loss universality theorem (Theorem 1.2), and numbered results 1.3, 2.1, 2.2, 2.3, 3.1, 4.1, 5.1, 5.2, 8.1, 8.2, 8.3, 9.1, 9.2 and 9.3 of V1. See the archived original release for its exact historical scope.

The verified source subset contains exactly the 216 owners in the verified dependency closure, the isolated import-only entry point `DoubleCriticalVerifiedV1.lean`; the original separate named audit is preserved in the [V1 release history](https://github.com/obinnaokechukwu/math-results/blob/a95d79555b87735d9c95332b8e33718ee44956d6/results/double-critical-conjecture/DoubleCriticalVerifiedV1Audit.lean).

The separate [`DoubleCritical/Erdos628.lean`](DoubleCritical/Erdos628.lean) file is an independently prepared source-only candidate for the explicit Erdős Problem 628 negation. It has not been kernel-elaborated or axiom-audited and is not imported by the verified entry point or included in the verified tally.

Headline declarations: `DoubleCritical.explicit96_main_counterexample` and `DoubleCritical.SpecialForms.double_critical_universality`.

### Historical V1 local verification

The unchanged proof sources were independently checked using Lean 4.37.1 and Mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The isolated import root (22 direct imports, 216 transitive project dependencies, no own declarations) and separate named audit passed. All 31 audited names require only standard Lean axioms: 30 use `propext`, `Classical.choice`, and `Quot.sound`; `DoubleCritical.ExplicitConstants.exact_k_star` uses only `propext`. The named audit includes companion declarations for the sixteen numbered results and the verified cycle-power example.

Reproduce on the pinned toolchain:

```sh
lake build DoubleCriticalVerifiedV1
```

The exact-source import and named audit have passed; a fresh Lake build from this standalone packaging is pending. No GitHub Actions or Palomar checks were run.
