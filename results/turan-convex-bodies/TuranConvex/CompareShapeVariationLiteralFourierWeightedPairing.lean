module
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationSquare

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem compareShapeVariation_literalFourier_weighted_energy_pairing
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : Integrable f) (hw : Integrable fun x => (w x : ℂ)) :
    (∫ ξ, (w ξ : ℂ) * (‖compareShapeVariation_manuscriptLiteralFourier f ξ‖ : ℂ)^2) =
      ∫ x, compareShapeVariation_manuscriptLiteralFourier (fun ξ => (w ξ : ℂ)) x *
        compareShapeVariation_literalAutocorrelation f x := by
  have h := compareShapeVariation_manuscriptLiteralFourier_l1_pairing
    (compareShapeVariation_literalAutocorrelation f) (fun x => (w x : ℂ))
    (compareShapeVariation_literalAutocorrelation_integrable f hf) hw
  simp_rw [compareShapeVariation_literalFourierAutocorrelation_square f hf,
    Complex.mul_conj'] at h
  exact h
end TuranConvex
