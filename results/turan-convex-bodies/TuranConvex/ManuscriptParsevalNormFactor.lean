module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TuranConvex

public theorem manuscript_parseval_factor_converts_norm
    (C A B : ℝ) (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : A^2 = C⁻¹ * B^2) :
    (Real.sqrt C)⁻¹ * B = A := by
  have hs : (Real.sqrt C)^2 = C := Real.sq_sqrt hC.le
  have hp : 0 ≤ (Real.sqrt C)⁻¹ * B :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg C)) hB
  apply (sq_eq_sq₀ hp hA).mp
  rw [mul_pow, inv_pow, hs, h]

end TuranConvex
