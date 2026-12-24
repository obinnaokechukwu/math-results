module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TuranConvex.CompareShapeVariationPhysicalTangentChart
import TuranConvex.CompareShapeVariationChartSegmentGeometry
import TuranConvex.CompareShapeVariationChartGradientBound
import TuranConvex.CompareShapeVariationChartPhysicalMVT
import TuranConvex.CompareShapeVariationIntrinsicDerivativeComposition
import TuranConvex.CompareShapeVariationIntrinsicTangentPortal

public section

namespace TuranConvex

theorem compareShapeVariation_intrinsicChartPointwiseResidual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (G : E → E) (θ z : E) (Δ M : ℝ)
    (hθ : ‖θ‖ = 1) (hzθ : inner ℝ θ z = 0) (hz : ‖z‖ ≤ (1:ℝ)/2)
    (hGtan : ∀ x : E, ‖x‖ = 1 → inner ℝ (G x) x = 0)
    (hF : ∀ x : E, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F ((v : E) + Real.sqrt (1-‖(v : E)‖^2) • x))
      ((innerSL ℝ (G x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0)
    (hM : ∀ x : E, ‖x‖ = 1 → ‖G x‖ ≤ M)
    (hΔ : ∀ x : E, ‖x‖ = 1 → ‖x-θ‖ ≤ 2*‖z‖ → ‖G x-G θ‖ ≤ Δ) :
    |F (z + Real.sqrt (1-‖z‖^2) • θ) - F θ - inner ℝ (G θ) z| ≤
      (Δ + 2*M*‖z‖)*‖z‖ := by
  let f : E → ℝ := fun y => F (‖y‖⁻¹ • y)
  let D (x : E) : E →L[ℝ] ℝ := innerSL ℝ (G x)
  have hd (x : E) (hx : ‖x‖ = 1) : HasFDerivAt f (D x) x := by
    obtain ⟨P, hP⟩ := compareShapeVariation_unitTangentPortal x hx
    exact compareShapeVariation_intrinsicChart_derivativeOfRadialExtension
      x (G x) F hx (hGtan x hx) P hP (hF x hx)
  have hzsq : ‖z‖^2 < 1 := by
    have hh : ‖z‖^2 ≤ ((1:ℝ)/2)^2 :=
      (sq_le_sq₀ (norm_nonneg z) (by norm_num)).mpr hz
    exact hh.trans_lt (by norm_num)
  have hsite (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
      let c := Real.sqrt (1-r^2*‖z‖^2)
      let x := r • z + c • θ
      (1:ℝ)/2 ≤ c ∧ ‖x‖ = 1 ∧ ‖x-θ‖ ≤ 2*‖z‖ :=
    compareShapeVariation_physicalChartSegmentGeometry θ z r hθ hzθ hz hr₀ hr₁
  have h := compareShapeVariation_physicalChartLineRemainder
    θ z (G θ) f D ((Δ+2*M*‖z‖)*‖z‖) hzsq
    (fun r hr => hd _ (hsite r hr.1 hr.2).2.1) (by
      intro r hr
      let c := Real.sqrt (1-r^2*‖z‖^2)
      let x := r • z + c • θ
      have hphysical : (1:ℝ)/2 ≤ c ∧ ‖x‖ = 1 ∧ ‖x-θ‖ ≤ 2*‖z‖ :=
        hsite r hr.1 hr.2.le
      have hk : (-(2*r*‖z‖^2))/(2*c) = -(r*‖z‖^2/c) := by
        have hc0 : c ≠ 0 := by linarith only [hphysical.1]
        field_simp [hc0]
      change ‖inner ℝ (G x) (z + ((-(2*r*‖z‖^2))/(2*c)) • θ) -
        inner ℝ (G θ) z‖ ≤ _
      rw [Real.norm_eq_abs, hk, neg_smul, ← sub_eq_add_neg]
      exact compareShapeVariation_chartGradientPairingBound θ z (G x) (G θ)
        r c Δ M hθ hr.1 hr.2.le hphysical.1
        (hΔ x hphysical.2.1 hphysical.2.2) (hM x hphysical.2.1))
  have hunit : ‖z + Real.sqrt (1-‖z‖^2) • θ‖ = 1 :=
    (compareShapeVariation_tangentChart_trialNormal θ z hθ hzθ hzsq).2.1
  simpa only [f, hunit, hθ, inv_one, one_smul] using h

end TuranConvex
