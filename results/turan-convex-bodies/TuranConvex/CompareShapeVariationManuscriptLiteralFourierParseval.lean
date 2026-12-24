module
public import Turan.Standalone.PoissonLiteralEnergyLimit
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationL2Continuous
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationL2Bound

open MeasureTheory

namespace TuranConvex

public theorem compareShapeVariation_manuscriptLiteralFourier_parseval
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume) :
    Integrable (fun ξ => ‖compareShapeVariation_manuscriptLiteralFourier f ξ‖^2) ∧
    (∫ x, ‖f x‖^2) =
      (((2 * Real.pi)^d)⁻¹ * ∫ ξ, ‖compareShapeVariation_manuscriptLiteralFourier f ξ‖^2) := by
  let B : ℝ := ∫ x, ‖f x‖^2
  have hc := compareShapeVariation_literalAutocorrelation_l2_continuous f hf₂
  obtain ⟨hz, hB⟩ := compareShapeVariation_literalAutocorrelation_l2_bound f hf₂
  obtain ⟨hInt, he⟩ := TuranLiteralPoisson.literal_fourier_energy_of_actual_autocorrelation
    f hf₁ hc B hB
  refine ⟨hInt, ?_⟩
  change B = _
  rw [he, hz, Complex.ofReal_re, ← mul_assoc, inv_mul_cancel₀, one_mul]
  positivity
end TuranConvex
