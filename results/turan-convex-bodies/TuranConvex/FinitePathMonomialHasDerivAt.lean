module
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TuranConvex

/-- Exact first derivative of a monomial along an actual differentiable
coordinate path. This is the pointwise analytic bridge for the rotation
generators on the finite monomial restriction filtration. -/
public theorem finite_path_monomial_hasDerivAt
    (d : ℕ) (a : Fin d → ℕ) (f : Fin d → ℝ → ℝ)
    (v : Fin d → ℝ) (t : ℝ)
    (hf : ∀ i,HasDerivAt (f i) (v i) t) :
    HasDerivAt (fun s => ∏ i, (f i s)^(a i))
      (∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, (f j t)^(a j))*
        ((a i:ℝ)*(f i t)^(a i-1)*v i)) t := by
  classical
  have h (i : Fin d) : HasDerivAt (fun s => (f i s)^(a i))
      ((a i:ℝ)*(f i t)^(a i-1)*v i) t := by
    exact (hf i).fun_pow (a i)
  simpa only [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => h i))

end TuranConvex
