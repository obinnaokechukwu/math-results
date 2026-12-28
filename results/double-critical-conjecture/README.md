# Universality of double-critical graphs: a disproof of the Erdős–Lovász conjecture

## Abstract

The double-critical graph conjecture of Erdős and Lovász (1966) asserts that every connected double-critical graph is complete. We construct noncomplete double-critical graphs for every sufficiently large chromatic number, disproving the conjecture. More precisely, the construction applies for every $k\ge 10\cdot 2^{100}\cdot 3^{95}+1$ and yields a connected $k$-chromatic graph in which deleting the ends of any edge saves two colors. This also disproves the Erdős–Lovász Tihany conjecture (Erdős Problem 628), already in the $(2,k-1)$ case. Mozhan and Stiebitz settled the five-color case affirmatively. Our conclusion conflicts with the general affirmative assertion of Dharmarajan and Ramachandran, even for graphs with a universal vertex. The construction gives a universality theorem. Both main theorems have been formally verified in Lean. Given a finite graph $H$, choose a family of its cliques closed under subsets and containing all singletons. We embed $H$ as an induced subgraph of a double-critical graph so that deleting any set $X$ of its vertices saves the smaller of $\chi(H[X])$ and one plus the largest size of a chosen clique in $X$. First we realize the clique sizes as losses on the marked vertices. Adding one stable set then raises each of these losses by one whenever the chromatic upper bound permits it.

**Lean:** [Code](./) · **Paper:** [Hexagon](https://hexagonmath.org/2612.10134v1)

## Verification scope

This is the verified subset of the paper: **16 of 17 numbered results**, including the main counterexample (Theorem 1.1) and prescribed-loss universality theorem (Theorem 1.2), and numbered results 1.3, 2.1, 2.2, 2.3, 3.1, 4.1, 5.1, 5.2, 8.1, 8.2, 8.3, 9.1, 9.2 and 9.3. **Remark 9.4, the exhaustive census, is not formally verified and is not part of this release.** No claim of full-paper verification is made.

The verified source subset contains exactly the 216 owners in the verified dependency closure, the isolated import-only entry point `DoubleCriticalVerifiedV1.lean`, and the named audit `DoubleCriticalVerifiedV1Audit.lean`.

The separate [`DoubleCritical/Erdos628.lean`](DoubleCritical/Erdos628.lean) file is an independently prepared source-only candidate for the explicit Erdős Problem 628 negation. It has not been kernel-elaborated or axiom-audited and is not imported by the verified entry point or included in the verified tally.

Headline declarations: `DoubleCritical.explicit96_main_counterexample` and `DoubleCritical.SpecialForms.double_critical_universality`.

## Original problem sources

- P. Erdős, [Problems, Problem 2](https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1), in P. Erdős and G. Katona (eds.), *Theory of Graphs*, proceedings of the 1966 Tihany colloquium, Academic Press, 1968, p. 361.
- K.-i. Kawarabayashi, A. S. Pedersen and B. Toft, [Double-critical graphs and complete minors](https://doi.org/10.37236/359), *Electronic Journal of Combinatorics* 17 (2010), R87.

## Palomar status

Not submitted to Palomar. No Comparator or registry qualification is claimed.

## Local verification

The unchanged proof sources were independently checked using Lean 4.37.1 and Mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The isolated import root (22 direct imports, 216 transitive project dependencies, no own declarations) and separate named audit passed. All 31 audited names require only standard Lean axioms: 30 use `propext`, `Classical.choice`, and `Quot.sound`; `DoubleCritical.ExplicitConstants.exact_k_star` uses only `propext`. The named audit includes companion declarations for the sixteen numbered results and the verified cycle-power example.

Reproduce on the pinned toolchain:

```sh
lake build DoubleCriticalVerifiedV1
lake env lean -j1 -M3000 -DElab.async=false -DwarningAsError=true DoubleCriticalVerifiedV1Audit.lean
```

The exact-source import and named audit have passed; a fresh Lake build from this standalone packaging is pending. No GitHub Actions or Palomar checks were run.
