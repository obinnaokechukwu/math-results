module
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_poisson_correlation_zero
    {d : ℕ} (f k : EuclideanSpace ℝ (Fin d) → ℂ)
    (hG : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      k (p.1 - p.2) * (f p.1 * conj (f p.2))) (volume.prod volume))
    (hz : ∀ x, (∫ y, k (y - x) * f y) = 0) :
    (∫ t, k t * compareShapeVariation_literalAutocorrelation f t) = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := compareShapeVariation_literalAutocorrelationShear d
  let G (p : E × E) := k (p.1 - p.2) * (f p.1 * conj (f p.2))
  have hS := compareShapeVariation_literalAutocorrelationShear_preserving d
  have heq : G ∘ S = (fun p : E × E => k p.1 * (f (p.2 + p.1) * conj (f p.2))) := by
    funext p
    change k ((p.1 + p.2) - p.2) * (f (p.1 + p.2) * conj (f p.2)) = _
    rw [add_sub_cancel_right, add_comm p.1 p.2]
  have hGS : Integrable (G ∘ S) (volume.prod volume) :=
    hS.integrable_comp_of_integrable hG
  calc
    _ = ∫ t : E, ∫ x : E, k t * (f (x + t) * conj (f x)) := by
      simp only [compareShapeVariation_literalAutocorrelation, integral_const_mul]
      rfl
    _ = ∫ p : E × E, (G ∘ S) p ∂volume.prod volume := by
      rw [heq]
      rw [heq] at hGS
      exact integral_integral hGS
    _ = ∫ p : E × E, G p ∂volume.prod volume := hS.integral_comp' G
    _ = ∫ x : E, ∫ y : E, G (y, x) := integral_prod_symm G hG
    _ = 0 := by
      apply integral_eq_zero_of_ae
      refine ae_of_all _ fun x => ?_
      simp only [G, ← mul_assoc, integral_mul_const]
      change (∫ y : E, k (y - x) * f y) * conj (f x) = (0 : ℂ)
      have hzero : (∫ y : E, k (y - x) * f y) = (0 : ℂ) := hz x
      rw [hzero, zero_mul]

end TuranConvex
