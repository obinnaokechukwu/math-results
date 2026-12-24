module
public import TuranConvex.LiteralFourierModulation

open MeasureTheory

namespace TuranConvex

public theorem manuscript_modulated_real_profile
    {d : ℕ} (w : EuclideanSpace ℝ (Fin d) → ℂ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (hF : ∀ x, compareShapeVariation_manuscriptLiteralFourier w x =
      ((c * K x : ℝ) : ℂ))
    (η y : EuclideanSpace ℝ (Fin d)) :
    compareShapeVariation_manuscriptLiteralFourier (manuscriptLiteralModulate η w) y =
      ((c * K (y - η) : ℝ) : ℂ) :=
  (manuscriptLiteralFourier_modulate w η y).trans (hF (y - η))

end TuranConvex
