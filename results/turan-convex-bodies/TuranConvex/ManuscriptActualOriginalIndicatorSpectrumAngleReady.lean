module
public import TuranConvex.ManuscriptActualOriginalStabilityGeometryReady
public import TuranConvex.ManuscriptSpectrumAngleReady
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
import TuranConvex.ManuscriptActualNormalizedIndicatorRealCompetitive
import TuranConvex.ManuscriptActualOriginalRealSpectrumAngleReady

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_actual_original_indicator_spectrum_angle_ready
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hEven : ∀ x ∈ K, -x ∈ K) (hInt : (interior K).Nonempty) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let CK := fun x : E => ((μ.real K : ℂ)⁻¹) *
      compareShapeVariation_literalAutocorrelation (K.indicator (fun _ : E => (1 : ℂ))) x
    ManuscriptSpectrumAngleReady μ
      (compareShapeVariation_manuscriptLiteralFourier CK)
      (manuscriptStabilityOmega K) (manuscriptStabilityKappa d)
      ((volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
      (manuscriptStabilityPolarMass K) := by
  intro E μ CK
  let V := μ.real K
  let c := fun x : E => (CK x).re
  have hV : 0 < V :=
    (manuscript_actual_original_stability_geometry_ready K hK hConv hEven hInt).body_volume_pos
  have hC := manuscript_actual_normalized_indicator_real_competitive K hK hConv hEven hV
  have hCK : CK = fun x : E => (c x : ℂ) := hC.1
  have hMass : (∫ x : E, c x ∂μ) = V := hC.2.2
  have hcPos : 0 < ∫ x : E, c x ∂μ := hMass.symm ▸ hV
  have hc := manuscript_actual_original_real_spectrum_angle_ready K hK hConv hEven hInt c hC.2.1 hcPos
  change ManuscriptSpectrumAngleReady μ (compareShapeVariation_manuscriptLiteralFourier CK)
    (manuscriptStabilityOmega K) (manuscriptStabilityKappa d) V (manuscriptStabilityPolarMass K)
  rw [hCK, ← hMass]
  exact hc

end TuranConvex
