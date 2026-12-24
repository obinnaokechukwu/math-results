module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import TuranConvex.ManuscriptIntrinsicTangentFieldRadialDerivativeBound
import TuranConvex.ManuscriptActualSphereVectorFieldChordalBound
import TuranConvex.CompareShapeVariationIntrinsicTangentPortal
import TuranConvex.CompareShapeVariationIntrinsicDerivativeComposition
import Mathlib.Tactic.Positivity

public section
namespace TuranConvex

/-- Actual support and tangent gradient chordal equicontinuity from
the intrinsic C² bounds. The Hessian hypothesis is on the tangential
projection of the actual chart derivative of the gradient, so it
does not assume a bounded ambient extension. -/
theorem manuscript_actual_intrinsic_C2_fields_uniform_chordal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (G : E → E) (B₀ B₁ H : ℝ)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hH : 0 ≤ H)
    (hFval : ∀ x : E, ‖x‖ = 1 → |F x| ≤ B₀)
    (hGval : ∀ x : E, ‖x‖ = 1 → ‖G x‖ ≤ B₁)
    (htan : ∀ x : E, ‖x‖ = 1 → inner ℝ (G x) x = 0)
    (hF : ∀ x : E, ‖x‖ = 1 → HasFDerivAt
      (fun z : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F ((z:E)+Real.sqrt (1-‖(z:E)‖^2) • x))
      ((innerSL ℝ (G x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0)
    (hHess : ∀ x : E, ‖x‖ = 1 →
      ∃ A : LinearMap.ker ((innerSL ℝ x).toLinearMap) →L[ℝ] E,
        HasFDerivAt
          (fun z : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
            G ((z:E)+Real.sqrt (1-‖(z:E)‖^2) • x)) A 0 ∧
        ∀ z, ‖A z-inner ℝ x (A z) • x‖ ≤ H*‖z‖) :
    let L := max (max (2*B₀) (2*B₁)) (max (2*B₁) (2*(B₁+H)))
    0 ≤ L ∧ ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
      |F y-F x| ≤ L*‖y-x‖ ∧ ‖G y-G x‖ ≤ L*‖y-x‖ := by
  intro L
  classical
  have hDF (x : E) (hx : ‖x‖ = 1) :
      HasFDerivAt (fun y : E => F (‖y‖⁻¹ • y)) (innerSL ℝ (G x)) x := by
    obtain ⟨P,hP⟩ := compareShapeVariation_unitTangentPortal x hx
    exact compareShapeVariation_intrinsicChart_derivativeOfRadialExtension
      x (G x) F hx (htan x hx) P hP (hF x hx)
  have hDFB (x : E) (hx : ‖x‖ = 1) : ‖innerSL ℝ (G x)‖ ≤ B₁ := by
    apply ContinuousLinearMap.opNorm_le_bound _ hB₁
    intro w
    change ‖inner ℝ (G x) w‖ ≤ B₁*‖w‖
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (G x) w).trans
      (mul_le_mul_of_nonneg_right (hGval x hx) (norm_nonneg _))
  have hDGEx (x : E) (hx : ‖x‖ = 1) :
      ∃ D : E →L[ℝ] E, HasFDerivAt (fun y : E => G (‖y‖⁻¹ • y)) D x ∧ ‖D‖ ≤ B₁+H := by
    obtain ⟨P,hP⟩ := compareShapeVariation_unitTangentPortal x hx
    obtain ⟨A,hA,hHA⟩ := hHess x hx
    have hHA' : ‖P.comp A‖ ≤ H := by
      apply ContinuousLinearMap.opNorm_le_bound _ hH
      intro z
      change ‖(P (A z):E)‖ ≤ H*‖z‖
      rw [hP]
      exact hHA z
    exact manuscript_intrinsic_tangent_field_radial_derivative_bound
      x hx G htan P hP A hA B₁ H hB₁ hH (hGval x hx) hHA'
  let D (x : E) : E →L[ℝ] E :=
    if hx : ‖x‖ = 1 then Classical.choose (hDGEx x hx) else 0
  have hDG (x : E) (hx : ‖x‖ = 1) :
      HasFDerivAt (fun y : E => G (‖y‖⁻¹ • y)) (D x) x := by
    rw [show D x = Classical.choose (hDGEx x hx) from dite_eq_left hx]
    exact (Classical.choose_spec (hDGEx x hx)).1
  have hDGB (x : E) (hx : ‖x‖ = 1) : ‖D x‖ ≤ B₁+H := by
    rw [show D x = Classical.choose (hDGEx x hx) from dite_eq_left hx]
    exact (Classical.choose_spec (hDGEx x hx)).2
  refine ⟨by dsimp only [L]; positivity,?_⟩
  intro x y hx hy
  have hFL := manuscript_actual_sphere_vector_field_chordal_bound
    F (fun x => innerSL ℝ (G x)) B₀ B₁ hB₀
    (fun z hz => by rw [Real.norm_eq_abs]; exact hFval z hz) hDFB hDF x y hx hy
  have hGL := manuscript_actual_sphere_vector_field_chordal_bound
    G D B₁ (B₁+H) hB₁ hGval hDGB hDG x y hx hy
  rw [Real.norm_eq_abs] at hFL
  exact ⟨hFL.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    hGL.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end TuranConvex
