module
public import TuranConvex.ManuscriptRealTuranAdmissible
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualAmbientFourierL1UniformDistance
import TuranConvex.ManuscriptActualLiteralNormalizedIndicatorSpectralDomain
import TuranConvex.ManuscriptActualRealAdmissibleSpectralDomain
import TuranConvex.ManuscriptActualOriginalBodyVolumePositive

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_actual_original_pointwise_distance_le_dK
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
    ∀ x : E, ‖(f x : ℂ)-CK x‖ ≤ dK := by
  intro E μ CK F dK
  have hVol : 0 < μ.real K := manuscript_actual_original_body_volume_positive K hK hInt
  have hF := manuscript_actual_real_admissible_spectral_domain K hK f hf
  have hC := manuscript_actual_literal_normalized_indicator_spectral_domain K hK hConv hEven hVol
  exact manuscript_actual_ambient_fourier_L1_controls_uniform_distance
    (fun x : E => (f x : ℂ)) CK
    hF.1 hC.1 hF.2.1 hC.2.1 hF.2.2.1 hC.2.2.1 hF.2.2.2.2.2.2.1 hC.2.2.2

end TuranConvex
