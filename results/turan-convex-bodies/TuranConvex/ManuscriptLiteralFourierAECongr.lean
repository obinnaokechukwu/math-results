module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing

open MeasureTheory

namespace TuranConvex

public theorem manuscript_literalFourier_congr_ae
    {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℂ)
    (h : f =ᵐ[volume] g) :
    compareShapeVariation_manuscriptLiteralFourier f =
      compareShapeVariation_manuscriptLiteralFourier g := by
  funext ξ
  unfold compareShapeVariation_manuscriptLiteralFourier
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

public theorem manuscript_literalFourier_zero_fun {d : ℕ} :
    compareShapeVariation_manuscriptLiteralFourier
      (0 : EuclideanSpace ℝ (Fin d) → ℂ) = 0 := by
  funext ξ
  unfold compareShapeVariation_manuscriptLiteralFourier
  simp only [Pi.zero_apply, mul_zero, integral_zero]

end TuranConvex
