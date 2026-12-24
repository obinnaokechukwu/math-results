module
public import TuranConvex.PublishedStatementSurface
public import TuranConvex.ManuscriptActualOriginalEllipsoidTuranValueAndRealUniqueness
import all TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
import all TuranConvex.ManuscriptActualComplexAndRealTuranMasses
import all TuranConvex.ManuscriptComplexPDRealPart
import all TuranConvex.ManuscriptRealPositiveDefiniteEvenAbsLeOne
import all TuranConvex.ManuscriptRealTuranAdmissible

public section

namespace TuranPublished
open MeasureTheory Set Metric
public theorem manuscript_actual_original_ellipsoid_turan_value_and_real_uniqueness
    {d : ℕ} (L : EuclideanSpace ℝ (Fin (d+1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d+1))) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let K := L '' B
    let CK := fun x : E => ((μ.real K : ℂ)⁻¹) *
      compareShapeVariation_literalAutocorrelation (K.indicator (fun _ : E => (1 : ℂ))) x
    manuscriptComplexTuranValue K = μ.real K ∧
      ∀ f : E → ℝ, ManuscriptRealTuranAdmissible K f → μ.real K ≤ ∫ x, f x →
        ∀ x : E, (f x : ℂ) = CK x := by
  exact TuranConvex.manuscript_actual_original_ellipsoid_turan_value_and_real_uniqueness L
end TuranPublished
