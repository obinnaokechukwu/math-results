module
public import TuranConvex.ManuscriptBoasKacEvenSupportedInverseRepresentative
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
import TuranConvex.ManuscriptPwsCarrierRealTrace
import TuranConvex.ManuscriptActualSupportedRepresentativePointwiseNormalizedForward
import TuranConvex.ManuscriptBoasKacEvenTraceRotation
import TuranConvex.ManuscriptLiteralFourierInverseCandidateDomain
import TuranConvex.ManuscriptRealProjectionEvenSpectrum
import TuranConvex.ManuscriptScaledRealPartSupportedRepresentative
import TuranConvex.ManuscriptBallNormalizedRealRepresentativeLiteralFourier

open MeasureTheory Set
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_even_radial_real_representative_ball_normalized
    {d : ℕ} (g : ℝ → ℂ) (W : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Icc (-1 : ℝ) 1))) (hW : Function.Even W)
    (hF : ∀ r : ℝ, ‖∫ x, g x * Complex.exp (((-(x : ℂ)) * Complex.I) * (r : ℂ))
      ∂(volume.restrict (Icc (-1 : ℝ) 1))‖ ^ 2 = W r)
    (hWeight : IntegrableOn (fun r : ℝ => r^d • W r) (Ioi 0))
    (hE : MemLp (manuscript_pws_carrier_real_trace
      (manuscript_boas_kac_even_radial_carrier (d+1) g)) 2 volume)
    (hZeros : (manuscript_literalFourier_actual_Lp2_equiv (d+1)).symm
      (hE.toLp (manuscript_pws_carrier_real_trace
        (manuscript_boas_kac_even_radial_carrier (d+1) g))) =ᵐ[
          (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).restrict {x | 1 < ‖x‖}]
        (fun _ => 0)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := Metric.closedBall (0 : E) 1
    let b := (volume : Measure E).real S
    let T := manuscript_pws_carrier_real_trace (manuscript_boas_kac_even_radial_carrier (d+1) g)
    ∃ U : E → ℂ, tsupport U ⊆ S ∧ Integrable U ∧ MemLp U 2 volume ∧
      (∀ x, (U x).im = 0) ∧
      (∀ L : E ≃ₗᵢ[ℝ] E, (U ∘ L) =ᵐ[volume] U) ∧
      ∀ ξ, compareShapeVariation_manuscriptLiteralFourier U ξ = (b : ℂ) * ((T ξ).re : ℂ) := by
  intro E S b T
  let α : ℝ := (Real.sqrt ((2*Real.pi)^(d+1)))⁻¹
  let v := (manuscript_literalFourier_actual_Lp2_equiv (d+1)).symm (hE.toLp T)
  let G := S.indicator (fun x => v x)
  obtain ⟨hRep,hSupp,hG₁,hG₂,hRot⟩ :=
    manuscript_boas_actual_even_inverse_supported_rotational_representative g hE hZeros
  have hAd := manuscript_boas_kac_actual_radial_carriers_admissible g W hg hW hF hWeight
  have hTC : Continuous T := manuscript_pws_carrier_real_trace_continuous _ hAd.1.1
  have hForward (ξ : E) : (α : ℂ) * compareShapeVariation_manuscriptLiteralFourier G ξ = T ξ :=
    manuscript_actual_inverse_representative_normalized_forward_pointwise T G hTC hE hG₁ hG₂ hRep ξ
  have hα : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (Real.sqrt_pos.2 (pow_pos (mul_pos (zero_lt_two : (0 : ℝ) < 2) Real.pi_pos) _)).ne')
  have hEven : Function.Even (compareShapeVariation_manuscriptLiteralFourier G) := by
    intro ξ
    apply mul_left_cancel₀ hα
    rw [hForward (-ξ), hForward ξ]
    have H := congrFun (manuscript_boas_actual_even_trace_orthogonal g
      (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E)) ξ
    simpa only [Function.comp_apply, LinearIsometryEquiv.coe_neg] using H
  have hProj := manuscript_literalFourier_real_projection_of_even_spectrum G hG₁
    (manuscript_integrable_conj hG₁) hEven
  obtain ⟨hU,hU₁,hU₂,hReal,hInvariant⟩ :=
    manuscript_scaled_real_part_supported_representative G (b*α) hSupp hG₁ hG₂ hRot
  exact ⟨_,hU,hU₁,hU₂,hReal,hInvariant,
    manuscript_ball_normalized_real_representative_literal_fourier G T b α hForward hProj⟩

end TuranConvex
