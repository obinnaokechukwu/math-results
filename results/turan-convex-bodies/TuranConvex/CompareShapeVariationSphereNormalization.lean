module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.NormNum

public section

namespace TuranConvex

theorem compareShapeVariation_unitNormalization_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (hx : ‖x‖ = 1) :
    ∃ D : E →L[ℝ] E,
      HasFDerivAt (fun y : E => ‖y‖⁻¹ • y) D x ∧
      ∀ w : E, D w = w - inner ℝ x w • x := by
  have hn : HasFDerivAt (fun y : E => ‖y‖) (innerSL ℝ x) x := by
    have hsq : ‖x‖^2 ≠ 0 := by rw [hx, one_pow]; exact one_ne_zero
    have hs := HasFDerivAt.sqrt (hasStrictFDerivAt_norm_sq x).hasFDerivAt hsq
    have hf : (fun y : E => Real.sqrt (‖y‖^2)) = fun y : E => ‖y‖ := by
      funext y
      exact (Real.sqrt_sq_eq_abs _).trans (abs_of_nonneg (norm_nonneg y))
    rw [hf, hx, one_pow, Real.sqrt_one] at hs
    have hcoef : ((1 / (2*1) : ℝ) • (2 • innerSL ℝ x)) = innerSL ℝ x := by
      rw [two_smul, smul_add, ← add_smul]
      have hs : (1 / (2*1) : ℝ) + 1 / (2*1) = 1 := by norm_num
      rw [hs, one_smul]
    rw [hcoef] at hs
    exact hs
  have hn0 : ‖x‖ ≠ 0 := by rw [hx]; exact one_ne_zero
  have hi : HasFDerivAt (fun y : E => ‖y‖⁻¹) (-(innerSL ℝ x)) x := by
    have hc := HasDerivAt.comp_hasFDerivAt x (hasDerivAt_inv hn0) hn
    simpa only [Function.comp_def, hx, one_pow, inv_one, neg_one_smul] using hc
  refine ⟨_, HasFDerivAt.smul hi (hasFDerivAt_id x), ?_⟩
  intro w
  simp [hx, innerSL_apply_apply, sub_eq_add_neg]

end TuranConvex
