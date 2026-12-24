module
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

open ContinuousLinearMap

namespace TuranConvex

/-- The true radial derivative of the norm away from the origin, with
the derivative normalized to an actual unit vector. -/
public theorem manuscript_radial_norm_differential
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsq : ‖x‖^2 ≠ 0 := pow_ne_zero _ hn
  have hs := HasFDerivAt.sqrt (hasStrictFDerivAt_norm_sq x).hasFDerivAt hsq
  have hf : (fun y : E => Real.sqrt (‖y‖^2)) = fun y : E => ‖y‖ :=
    funext fun y => Real.sqrt_sq (norm_nonneg y)
  rw [hf, Real.sqrt_sq (norm_nonneg x)] at hs
  have hc : (1/(2*‖x‖):ℝ)*2 = ‖x‖⁻¹ := by
    rw [one_div,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0),mul_one]
  have hcoef : (1/(2*‖x‖):ℝ) • (2 • innerSL ℝ x) = innerSL ℝ (‖x‖⁻¹ • x) := by
    rw [two_smul,smul_add,← add_smul]
    have hcc : (1/(2*‖x‖):ℝ)+1/(2*‖x‖) = ‖x‖⁻¹ :=
      (two_mul _).symm.trans ((mul_comm 2 _).trans hc)
    rw [hcc]
    ext v
    change ‖x‖⁻¹ * inner ℝ x v = inner ℝ (‖x‖⁻¹ • x) v
    rw [real_inner_smul_left]
  rw [hcoef] at hs
  exact hs

end TuranConvex
