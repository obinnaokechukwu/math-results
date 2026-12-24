# Most convex bodies are not Turán domains

## Abstract

For an origin-symmetric convex body $K$, let $\mathcal T(2K)$ be the supremum of $\int f$ over continuous positive definite functions supported in $2K$ with $f(0)=1$. The normalized autocorrelation of the indicator of $K$ attains the value $|K|$. We show that not every origin-symmetric convex body is a Turán domain. This disproves the conjecture discussed by Kolountzakis and Révész and its equivalent formulation by Vaaler and Kelly. In every dimension at least two, strict inequality holds on a Hausdorff open dense set. We give an explicit strictly convex planar example. The construction uses interference between nearby boundary points to preserve Fourier positivity.

A polar-volume upper bound with a correction vanishing exactly on ellipsoids yields a lower bound for the Blaschke–Santaló deficit. Near the unit ball the relative excess is $o(\|h_K-1\|_{C^2}^2)$, where $h_K$ is the support function. Along deformations $h_s=1+\sum_{i=1}^m s^ip_i$ with even polynomials $p_i$ on the sphere, the excess is smaller than every power of $|s|$. We also bound the distance of every real competitor attaining at least $|K|$ from the normalized autocorrelation in terms of the volume product. Along the same deformations this distance vanishes to every order.

**Lean:** [Code](./) · **Paper:** [Hexagon](https://hexagonmath.org/2612.05361v1)

## Original problem sources

- M. N. Kolountzakis and S. Gy. Révész, [On a problem of Turán about positive definite functions](https://doi.org/10.1090/S0002-9939-03-07023-0), Proc. Amer. Math. Soc. 131 (2003), 3423–3430.
- G. Bianchi and M. Kelly, [A Fourier analytic proof of the Blaschke–Santaló inequality](https://doi.org/10.1090/proc/12785), Proc. Amer. Math. Soc. 143 (2015), 4901–4912; Section 4, Conjecture.
- M. N. Kolountzakis and S. Gy. Révész, [Turán's extremal problem for positive definite functions on groups](https://doi.org/10.1112/S0024610706023234), J. London Math. Soc. (2) 74 (2006), 475–496.

## Palomar status

The mathematical source proofs and integrated release roots have passed native Lean checks under the pinned toolchain. The first hosted clean build succeeded, but the Comparator rejected the original statement interface. The revised interface uses the ordinary `TuranPublished` namespace and twenty proved wrappers around the unchanged library theorems. Independent local checks confirmed all twenty statement heads match the originals modulo that namespace, and the Challenge and Solution have matching elaborated statement heads and supporting declarations. A fresh hosted clean build and official stock Comparator for this revised snapshot remain pending.

The twenty advertised declarations in `TuranPublished` include the Hausdorff open-dense strict locus and its regular subclasses; the explicit strictly convex planar witness and exact ratio interval; the corrected polar-volume bound, ellipsoid equality and Blaschke–Santaló deficit; the actual C¹ shape and C² little-o estimates; the unconditional all-order polynomial gain and competitive discrepancy; global competitive stability and real uniqueness on ellipsoids; the exact sampling and product statements; and the separate smooth fourfold-oval area and all-order flatness. The full proof library also preserves the supporting mathematical results throughout the paper.

## Local verification

Pinned Lean `v4.37.1`, Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The 1,201 native-checked underlying library proof modules are unchanged. A fresh partitioned audit of 1,588 distinct library declarations and 65 manuscript declarations passed. For the revised public interface, direct Lean elaboration of the stock-only statement surface, all seventeen wrapper modules, Challenge and integrated Solution passed; all twenty public theorems passed the fresh named audit. Independent correspondence checks covered the exact statement heads and supporting declarations. The statement-only Challenge contains twenty intentional proof placeholders, not used by the Solution.

Pending hosted checks on the final release snapshot:

- Clean `lake build` (actual Lean project, Challenge and Solution)
- `lake env lean Audit.lean` and `lake env lean PublishedAudit.lean` (library and published named-axiom audit rechecks)
- Official stock Comparator with a temporary configuration registering the bundled NanoDa and con-ron kernels (`lake comparator --config <temporary-config>`).
