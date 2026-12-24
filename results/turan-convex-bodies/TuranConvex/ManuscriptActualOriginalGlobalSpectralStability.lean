module
public import TuranConvex.ManuscriptRealTuranAdmissible
public import TuranConvex.ManuscriptActualOriginalStabilityGeometryReady
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
import TuranConvex.ManuscriptSpectrumAngleReady
import TuranConvex.ManuscriptActualOriginalRealSpectrumAngleReady
import TuranConvex.ManuscriptActualOriginalIndicatorSpectrumAngleReady

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_actual_original_global_spectral_stability
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hEven : ∀ x ∈ K, -x ∈ K) (hInt : (interior K).Nonempty)
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hf : ManuscriptRealTuranAdmissible K f)
    (hCompetitive : (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K ≤ ∫ x, f x) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let CK := fun x : E => ((μ.real K : ℂ)⁻¹) *
      compareShapeVariation_literalAutocorrelation (K.indicator (fun _ : E => (1 : ℂ))) x
    let F := compareShapeVariation_manuscriptLiteralFourier (fun x : E => (f x : ℂ))
    let G := compareShapeVariation_manuscriptLiteralFourier CK
    let dK := manuscriptStabilityKappa d * ∫ ξ : E, ‖F ξ-G ξ‖ ∂μ
    dK ≤ 4 * Real.sqrt (1 - μ.real K * manuscriptStabilityPolarMass K) := by
  intro E μ CK F G dK
  let V := μ.real K
  let I := ∫ x : E, f x ∂μ
  have hGeo := manuscript_actual_original_stability_geometry_ready K hK hConv hEven hInt
  have hI : 0 < I := hGeo.body_volume_pos.trans_le hCompetitive
  have hF := manuscript_actual_original_real_spectrum_angle_ready K hK hConv hEven hInt f hf hI
  have hG := manuscript_actual_original_indicator_spectrum_angle_ready K hK hConv hEven hInt
  exact manuscript_ready_spectral_angles_control_literal_gap μ F G
    (manuscriptStabilityOmega K) (manuscriptStabilityKappa d) (manuscriptStabilityPolarMass K) V I
    hGeo.kappa_pos hGeo.polar_mass_nonneg hGeo.body_volume_pos hCompetitive
    hGeo.omega_square hGeo.omega_mass hF hG

end TuranConvex
