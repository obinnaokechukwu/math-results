# Online two-tape simulation of multitape Turing machines in $\Theta(T\log T/\log\log T)$ time

## Abstract

The optimal online time for simulating $k$ tapes on $p$ tapes is $\Theta(T\log T/\log\log T)$ for every fixed $k>p\ge2$. This improves the $O(T\log T)$ upper bound of Hennie and Stearns (1966) and the $\Omega(T(\log T)^{1/(p+1)})$ lower bound of Paul for $p+1$ tapes on $p$. Aanderaa had earlier ruled out real-time reduction by one tape. The upper bound is attained with two tapes, using linear space and with no knowledge of the horizon. The simulator predicts head displacements across blocks and charges failed predictions to orthogonal components of the motion. For the lower bound, balanced changes in pop rates make the positions in $p+1$ binary pushdown stores uncertain at every scale. The lower bound holds even if on every fixed input each reply tuple need only be correct with probability $1/2+\gamma$ for a fixed $\gamma>0$. For the union of deterministic time classes over all finite tape counts, the upper bound gives $\mathsf{DTIME}(f)\subsetneq\mathsf{DTIME}(g)$ for arbitrary $f(n)\ge n$ and time-constructible $g$ with $f\log f/\log\log f=o(g)$.

**Lean:** [Code](./) · **Paper:** [Hexagon](https://hexagonmath.org/2612.04975v1)

## Original problem sources

- F. C. Hennie and R. E. Stearns, *Two-tape simulation of multitape Turing machines*, Journal of the ACM 13(4), 533–546 (1966). [DOI](https://doi.org/10.1145/321356.321362).
- W. J. Paul, *On-line simulation of k+1 tapes by k tapes requires nonlinear time*, Information and Control 53(1–2), 1–8 (1982). [DOI](https://doi.org/10.1016/S0019-9958(82)91055-5).
- O. Okechukwu, the paper linked above, Hexagon 2612.04975v1 (2026), Theorems 1.1, 7.1, 8.1 and Appendix B.

## Palomar status

Preparation; not registered. The exact current native Lean proof graph establishes the finite-controller, arbitrary-input cumulative online upper bound with two physical tapes and linear visited space, the expected-work pointwise and whole-transcript randomized lower bounds under the fair-coin law, and the deterministic time hierarchy. The same actual physical run provides the timing and report witnesses. The eight named Challenge statements have proved Solution counterparts; the Challenge has exactly eight intentional statement placeholders. Separate source-fidelity checks matched 95 model declarations and all eight theorem heads. After the source consolidation, two actual native audits of the original and final Solution produced byte-identical full theorem-type and universe-parameter representations for all eight heads, with identical standard axiom dependencies. These checks do not constitute official Comparator acceptance.

The lower store formulation uses valid nonunderflowing command words, which suffice for the universal-input lower bound. The independently native-verified auxiliary theorem `TwoTapes.Physical.Preparation.texActualTotalStoreFixedFiniteOrdinaryCommonBlankUpperMaterial` establishes a fixed finite deterministic ordinary two-tape controller with a single common blank, all total binary-store commands including empty pop and test, the actual first-reply cut and the shifted real-log upper bound. It is an additional exported theorem, not an extra Comparator target. Supporting operational statements are not all exposed as separate manuscript theorem names.

## Source layout

The proof sources are grouped by mathematical and operational role: `Proof/Machine`, `Proof/Simulation`, `Proof/Analysis`, `Proof/Lower`, `Proof/Hierarchy`, `Proof/Final`, and `Proof/Support`. Within simulation, entry, lanes, return, late continuation, epoch and core invariants have their own library source directories. The 36 categorized proof source directories and package-root Challenge and Solution use 38 Lake libraries with explicit module roots. Coherent proof-only chains are consolidated into retained module files; required imports and library roots were updated for the selected fusions. Public declaration names and the mathematical statements and proofs are preserved. The positive-local epoch support module remains included. Challenge, Solution, their audit and Comparator configuration retain their original names and locations.

The complete source inventory and import graph have been checked for unique module ownership and acyclicity. All affected proof owners and terminal audits have passed exact native requalification. The reorganized Lake configuration still requires a fresh standalone clean build and official Comparator verification.

## Local verification

- Pinned Lean `v4.37.1`, Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
- The pre-consolidation working version passed native checks for all 3,141 mathematical proof-source owners, including all 314 original lower-bound owners. After consolidation, all 897 affected proof owners passed native verification: 830 fresh proof-and-audit checks and 67 exact reuses of independently verified fresh consolidated proof artifacts with identical setups. All three final named audits passed: `TwoTapesReleaseAudit` (15), `TwoTapesReleaseTotalStoreAudit` (16), and `SolutionAudit` (103). The only axioms were `propext`, `Classical.choice`, and `Quot.sound`. The Challenge was separately compiled with exactly its eight intentional theorem placeholders.
- Native command form actually used: pinned `lean` with `-D Elab.async=false -j1 -s4096 -M3000 -DwarningAsError=true`, exact-module setup metadata and verified pinned imports (Challenge allowed its intentional warnings).
- Before consolidation, repository-required whitespace normalization of 52 proof-source files passed fresh native Lean and named audits with all five compiled facets byte-identical to the previous verified artifacts. The final consolidated dependency graph has passed its own native replay and terminal audits. A fresh standalone `lake build` and `lake comparator --config comparator.json` on the final package remain separate pending release gates. No official hosted verification or Registry acceptance is claimed.

## Proof map

| Manuscript claim or layer | Lean source and dependency direction |
| --- | --- |
| Public statements and witnesses | [Challenge](Challenge.lean) → [Solution](Solution.lean); [Solution axiom audit](SolutionAudit.lean) |
| Machine model and exact work clock | [Physical](Proof/Machine/Model/TwoTapes/Physical.lean) → [Schedule](Proof/Machine/Model/TwoTapes/Schedule.lean); machine primitives and measured simulation groups consume this interface. |
| Upper bound: physical recursion and epochs | [Recursive I4](Proof/Simulation/Epoch/Recursion/WindowTexActualSelectedCompleteFixedRecursiveI4MeasuredMaterial.lean) → [arbitrary-source online simulation](Proof/Simulation/Epoch/Outer/WindowTexActualSelectedCompleteFixedArbitrarySourceOnlineMeasuredMaterial.lean) → [finite-controller reduction](Proof/Simulation/Epoch/Outer/WindowTexActualFiniteControllerOnlineTapeReductionMeasuredMaterial.lean) |
| Lower bound: finite transcript counting and fair law | [finite ordinary real-log lower bound](Proof/Lower/Transcripts/TrailingOriginalPaperFiniteOrdinaryRealLogLower.lean); [finite trailing-store real-log lower bound](Proof/Lower/Transcripts/TrailingOriginalFiniteTrailingRealLogLower.lean); [ordinary standard fair law uniqueness](Proof/Lower/Probability/TrailingOriginalOrdinaryStandardFairUniqueness.lean) |
| Time hierarchy / diagonal machine | [measured hierarchy theorem](Proof/Hierarchy/Diagonal/WindowTexOriginalHierarchyMeasuredTimeHierarchyMaterial.lean); the hierarchy clock, description reader, interpreter and diagonal groups feed this endpoint. |
| Auxiliary total-store upper bound | [common-blank binary-store upper bound](Proof/Simulation/TotalStores/WindowTexActualTotalBinaryStoreFixedFiniteOrdinaryCommonBlankUpperMaterial.lean) |
| Integrated endpoints and audit | [release root](Proof/Final/TwoTapesRelease.lean); [total-store root](Proof/Final/TwoTapesReleaseTotalStore.lean); [complete named audit](Proof/Final/TwoTapesReleaseTotalStoreAudit.lean) |

Proof/Machine owns the shared transition model and small physical primitives. Proof/Simulation builds measured local operations, recursive children, complete epochs and stores from those primitives; Proof/Analysis supplies the corresponding energy and cost inequalities. Proof/Lower contains the independent counting/probability and transcript lower-bound arguments. Proof/Hierarchy contains the measured interpreter and diagonal construction. The public claim and witness files expose the manuscript endpoints; they do not import the audit roots. Proof/Final gathers the endpoint audits.

## Verified source consolidation

The selected 125 proof chains remove 173 source modules, leaving 2,975 Lean modules. Public declaration names and the mathematical statements and proofs are preserved. Each consolidated module passed strict raw declaration-type identity or a separately audited exact lambda-binder hygiene-owner-only structural type comparison; all affected downstream owners and three terminal audits subsequently passed. Three unchanged upper endpoint modules are physically placed in the epoch recursion and outer-simulation folders, retaining their logical module IDs and imports. The eight Challenge theorem counterparts were also re-audited in the original and final Solution environments with byte-identical full raw types and universe parameters. The verified pre-consolidation working snapshot is retained separately. A clean standalone package build, official Comparator verification, and Palomar registration remain pending.
