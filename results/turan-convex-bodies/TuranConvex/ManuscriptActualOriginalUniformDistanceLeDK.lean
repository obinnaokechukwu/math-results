module
public import TuranConvex.ManuscriptRealTuranAdmissible
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalPointwiseDistanceLeDK

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_actual_original_uniform_distance_le_dK
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hEven : ∀ x ∈ K, -x ∈ K)
    (hInt : (interior K).Nonempty) (f : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (hf : ManuscriptRealTuranAdmissible K f) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let CK := fun x : E => ((μ.real K : ℂ)⁻¹) *
      compareShapeVariation_literalAutocorrelation (K.indicator (fun _ : E => (1 : ℂ))) x
    let F := compareShapeVariation_manuscriptLiteralFourier (fun x : E => (f x : ℂ))
    let dK := ((2*Real.pi)^(d+1))⁻¹ *
      ∫ ξ : E, ‖F ξ - compareShapeVariation_manuscriptLiteralFourier CK ξ‖ ∂μ
    (∀ x : E, ‖(f x : ℂ)-CK x‖ ≤ dK) ∧
      sSup (range (fun x : E => ‖(f x : ℂ)-CK x‖)) ≤ dK := by
  intro E μ CK F dK
  have h (x : E) : ‖(f x : ℂ)-CK x‖ ≤ dK :=
    manuscript_actual_original_pointwise_distance_le_dK K hK hConv hEven hInt f hf x
  refine ⟨h,csSup_le (range_nonempty _) ?_⟩
  rintro _ ⟨x,rfl⟩
  exact h x

end TuranConvex
