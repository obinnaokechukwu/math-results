module
public import TuranConvex.ManuscriptActualOriginalStabilityGeometryReady
public import TuranConvex.ManuscriptSpectrumAngleReady
public import TuranConvex.ManuscriptRealTuranAdmissible
import TuranConvex.ManuscriptActualRealAdmissibleSpectralDomain
import TuranConvex.ManuscriptActualOriginalCompetitiveSqrtSpectrumOmegaPairing
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_actual_original_real_spectrum_angle_ready
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hEven : ∀ x ∈ K, -x ∈ K) (hInt : (interior K).Nonempty)
    (j : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hj : ManuscriptRealTuranAdmissible K j)
    (hJ : 0 < ∫ x, j x) :
    ManuscriptSpectrumAngleReady volume
      (compareShapeVariation_manuscriptLiteralFourier (fun x => (j x : ℂ)))
      (manuscriptStabilityOmega K) (manuscriptStabilityKappa d) (∫ x, j x)
      (manuscriptStabilityPolarMass K) := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let μ : Measure E := volume
  let J := ∫ x : E, j x ∂μ
  let Q := compareShapeVariation_manuscriptLiteralFourier (fun x : E => (j x : ℂ))
  let Ω := manuscriptStabilityOmega K
  let κ := manuscriptStabilityKappa d
  let m := manuscriptStabilityPolarMass K
  have S := manuscript_actual_real_admissible_spectral_domain K hK j hj
  have hQR : ∀ ξ, (Q ξ).im = 0 := S.2.2.2.2.1
  have hQP : ∀ ξ, 0 ≤ (Q ξ).re := S.2.2.2.2.2.1
  have hQI : Integrable Q μ := S.2.2.2.2.2.2.1
  have hQM : κ*(∫ ξ, (Q ξ).re ∂μ) = 1 := by
    have H' : (∫ ξ, (Q ξ).re ∂μ) = (2*Real.pi)^(d+1) := S.2.2.2.2.2.2.2
    rw [H']
    exact inv_mul_cancel₀ (pow_pos (mul_pos zero_lt_two Real.pi_pos) (d+1)).ne'
  have hAngle : Real.sqrt J*m ≤ κ*∫ ξ, Real.sqrt (Q ξ).re*Ω ξ ∂μ :=
    manuscript_actual_original_competitive_sqrt_spectrum_Omega_pairing K hK hConv hEven hInt j hj hJ
  exact ⟨hQR,hQP,Complex.reCLM.integrable_comp hQI,hQM,hAngle⟩

end TuranConvex
