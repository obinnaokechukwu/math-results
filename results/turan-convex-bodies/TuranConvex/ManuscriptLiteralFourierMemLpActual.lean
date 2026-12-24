module
public import TuranConvex.ManuscriptLiteralFourierMemLpFromInputs
public import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierParseval

open MeasureTheory

namespace TuranConvex

public theorem manuscript_literal_Fourier_memLp_actual
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    MemLp (compareShapeVariation_manuscriptLiteralFourier f) 2 volume :=
  manuscript_literal_Fourier_memLp_from_checked_inputs f
    (compareShapeVariation_literalFourier_continuous_bounded f h₁).1
    (compareShapeVariation_manuscriptLiteralFourier_parseval f h₁ h₂).1

end TuranConvex
