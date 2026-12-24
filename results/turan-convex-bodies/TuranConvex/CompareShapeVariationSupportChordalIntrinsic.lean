module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TuranConvex.CompareShapeVariationActualChordalTransfer
import TuranConvex.CompareShapeVariationIntrinsicDerivativeComposition
import TuranConvex.CompareShapeVariationIntrinsicTangentPortal

public section
namespace TuranConvex

theorem compareShapeVariation_actualSupportIntrinsicChordal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (F : E → ℝ) (G : E → E) (s B M : ℝ)
    (hB : 0 ≤ B) (hsmall : B * |s| ≤ (1:ℝ)/2)
    (hval : ∀ x : E, ‖x‖ = 1 → |F x| ≤ B)
    (hgrad : ∀ x : E, ‖x‖ = 1 → ‖G x‖ ≤ M)
    (hg : ∀ x : E, ‖x‖ = 1 → inner ℝ (G x) x = 0)
    (hF : ∀ x : E, ‖x‖ = 1 → HasFDerivAt
      (fun z : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F ((z : E) + Real.sqrt (1-‖(z : E)‖^2) • x))
      ((innerSL ℝ (G x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0)
    (hscale : ∀ x : E, ‖x‖ = 1 →
      sSup ((fun z : E => inner ℝ z x) '' K) = 1+s*F x) :
    let H := fun x : E => sSup ((fun z : E => inner ℝ z x) '' K)
    let L := max (2*B) (2*M)
    0 ≤ L ∧ ∀ θ : E, ‖θ‖ = 1 →
      (1:ℝ)/2 ≤ H θ ∧
      ∀ v : E, ‖v‖ = 1 → H θ-H v ≤ L * |s| * ‖θ-v‖ := by
  let H := fun x : E => sSup ((fun z : E => inner ℝ z x) '' K)
  let L := max (2*B) (2*M)
  have hd (x : E) (hx : ‖x‖ = 1) :
      HasFDerivAt (fun y : E => F (‖y‖⁻¹ • y)) (innerSL ℝ (G x)) x := by
    obtain ⟨P,hP⟩ := compareShapeVariation_unitTangentPortal x hx
    exact compareShapeVariation_intrinsicChart_derivativeOfRadialExtension x (G x) F hx
      (hg x hx) P hP (hF x hx)
  change 0 ≤ L ∧ ∀ θ : E, ‖θ‖ = 1 →
    (1:ℝ)/2 ≤ H θ ∧ ∀ v : E, ‖v‖ = 1 → H θ-H v ≤ L * |s| * ‖θ-v‖
  refine ⟨(mul_nonneg (by linarith) hB).trans (le_max_left _ _), ?_⟩
  intro θ hθ
  have hsθ : H θ = 1+s*F θ := hscale θ hθ
  constructor
  · have hm : |s*F θ| ≤ B * |s| := by
      rw [abs_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hval θ hθ) (abs_nonneg s)
    have hlow := (abs_le.mp (hm.trans hsmall)).1
    rw [hsθ]
    linarith only [hlow]
  · intro v hv
    have hsv : H v = 1+s*F v := hscale v hv
    have hh := compareShapeVariation_actualSphereChordalBound F G B M hB hval hgrad hd v θ hv hθ
    calc
      _ = s*(F θ-F v) := by rw [hsθ,hsv]; ring
      _ ≤ |s*(F θ-F v)| := le_abs_self _
      _ ≤ |s| * (L * ‖θ-v‖) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
      _ = _ := by ring

end TuranConvex
