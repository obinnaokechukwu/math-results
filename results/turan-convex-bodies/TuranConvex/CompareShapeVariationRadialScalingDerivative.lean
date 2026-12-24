module
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.FieldSimp

public section
namespace TuranConvex

theorem compareShapeVariation_radialExtensionDerivative_positiveScale
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (x g : E) (hx : x ≠ 0)
    (hF : HasFDerivAt (fun y : E => F (‖y‖⁻¹ • y)) (innerSL ℝ g)
      (‖x‖⁻¹ • x)) :
    HasFDerivAt (fun y : E => F (‖y‖⁻¹ • y)) (‖x‖⁻¹ • innerSL ℝ g) x := by
  let a : ℝ := ‖x‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hx)
  have heq (y : E) : ‖a • y‖⁻¹ • (a • y) = ‖y‖⁻¹ • y := by
    by_cases hy : y = 0
    · simp [hy]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul]
    have hh : (a * ‖y‖)⁻¹ * a = ‖y‖⁻¹ := by
      field_simp [ha.ne', norm_ne_zero_iff.mpr hy]
    rw [hh]
  have hlin : HasFDerivAt (fun y : E => a • y) (a • ContinuousLinearMap.id ℝ E) x :=
    HasFDerivAt.const_smul (hasFDerivAt_id x) a
  have hcomp := hF.comp x hlin
  have hcoef : (innerSL ℝ g).comp (a • ContinuousLinearMap.id ℝ E) = a • innerSL ℝ g := by
    ext w
    change inner ℝ g (a • w) = a * inner ℝ g w
    exact real_inner_smul_right _ _ _
  rw [hcoef] at hcomp
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (congrArg F (heq y)).symm)

end TuranConvex
