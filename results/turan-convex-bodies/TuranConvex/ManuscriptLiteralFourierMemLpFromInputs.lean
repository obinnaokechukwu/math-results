module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.ManuscriptLpTwoFromNormSquare

open MeasureTheory

namespace TuranConvex

public theorem manuscript_literal_Fourier_memLp_from_checked_inputs
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (hcont : Continuous (compareShapeVariation_manuscriptLiteralFourier f))
    (henergy : Integrable (fun ξ => ‖compareShapeVariation_manuscriptLiteralFourier f ξ‖^2)) :
    MemLp (compareShapeVariation_manuscriptLiteralFourier f) 2 volume :=
  manuscript_memLp_two_of_integrable_norm_sq _
    hcont.stronglyMeasurable.aestronglyMeasurable henergy

end TuranConvex
