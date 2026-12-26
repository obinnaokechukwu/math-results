# Sharp sparse bases in finite groups and Latin hypercubes

## Abstract

A basis for a subset $A$ of a group $G$ is a set $B$ with $A\subseteq BB$. We prove the Erdős–Newman condition for every finite group, answering a question of Alon, Bukh and Sudakov. In every group of order $N$, the largest minimum size of a basis for at most $\sqrt N$ elements is
$(4+o(1))\sqrt N\log\log N/\log N$. A uniformly chosen set of $\lfloor\sqrt N\rfloor$ elements requires this many with high probability.

The proof uses only the Latin square property of the multiplication table. For fixed $h\ge2$ the corresponding extremal size for $\lfloor N^{1/h}\rfloor$ targets is $(h^2/(h-1)+o(1))N^{1/h}\log\log N/\log N$. The key is a dichotomy. Large intersections between rows give an inexpensive cover directly. Otherwise a second moment for witnesses containing a specified symbol shows that rare rows cover many different symbols. We extend the method to overlapping requests with unequal coordinate costs and give a deterministic polynomial-time construction for fixed $h$. For sets of integers we also determine the counting-function threshold for a uniform guarantee of a thin basis.

**Lean:** [Code](./) · **Paper:** [Hexagon](https://hexagonmath.org/2612.06158v1)

## Original problem sources

N. Alon, B. Bukh and B. Sudakov, [Discrete Kakeya-type problems and small bases](https://doi.org/10.1007/s11856-009-0115-9), *Israel J. Math.* 174 (2009), 285–301; see [arXiv:0711.1604v2](https://arxiv.org/abs/0711.1604v2), Theorem 1.4, Corollary 1.5 and the last remark of Section 3.

## Palomar status

The full mathematical proof and all three compact ordinary-machine algorithm
paths have been verified locally. The stock sandboxed Comparator previously accepted the 53 mathematical selectors
in [comparator.json](comparator.json) using a multi-file Challenge. The original
Challenge and ChallengeData files are preserved as the historical reproduction
fixture under [scripts/math53-original/](scripts/math53-original/). The active
standalone canonical Challenge preserves the exact declaration tokens and
53 target heads but awaits new official verification.

A separate original-module-path runtime Comparator accepted 11 runtime selectors
with independently built and freshly exported Challenge and Solution trees,
standard-only axioms and the default Lean kernel. Its configuration is
[scripts/runtime-comparator/comparator.json](scripts/runtime-comparator/comparator.json).
The historical 53 and 11 runs are distinct; neither is a new canonical-Challenge
verdict. No merged 64-target run or Registry registration is claimed. Official
hosted verification of the new standalone Challenge is pending.

The proof uses exact integer flooring for the grid penalty denominator in
Section 7; the stronger penalty has the same required asymptotic scale and
the source parameter proof establishes its positivity and negligibility.

## Local verification

Lean 4.37.1 and Mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
are pinned. The integrated mathematical and runtime proof source completed
10,543 warning-strict build jobs and 15,486 named axiom audits (15,269
paper-specific and 217 reused generic machine declarations), using only
`propext`, `Classical.choice` and `Quot.sound` or no axioms.

The exact integrated audit source is generated from its root list instead
of committing an oversized audit file:

```sh
lake --wfail build SharpSparseBases Solution
python3 scripts/generate-audit.py > /tmp/SharpSparseBasesAudit.lean
lake env lean -DwarningAsError=true /tmp/SharpSparseBasesAudit.lean
```

The active math53 Challenge is a standalone, stock-import-only source generated
from all 133 historical ChallengeData dependencies. It contains exactly the
53 intended holes; the Solution imports no Challenge placeholders. The historical
ChallengeData reproduction fixture is outside the active Lake module roots. The separate runtime Challenge uses 11 advertised proof holes
in eight dedicated original-path fixtures. See the [exact Challenge-hole roster](scripts/challenge-hole-roster.json),
[scripts/runtime-comparator/target-holes.json](scripts/runtime-comparator/target-holes.json)
and the source-only reconstruction instructions:

```sh
python3 scripts/runtime-comparator/reconstruct.py /path/to/new-runtime-check --source .
MATHLIB_CACHE=/path/to/pinned/lake/packages bash scripts/runtime-comparator/run.sh /path/to/new-runtime-check 1
```

The runtime runner requires the pinned Lean toolchain, bundled lake and
leanexport, bubblewrap and the nine pinned packages. It independently builds
and exports both source trees before calling the stock sandboxed Comparator
on their actual exports. Generated audit files, caches, exports and logs
are excluded.

The initial source import preserves the previously verified proof and Challenge
bytes, including the exact historical whitespace diagnostics in the
[immutable source import record](scripts/immutable-source-whitespace.json).
No Solution proof source or historical Challenge fixture is reformatted, and no
new diagnostic is permitted under this record.
