module
public import TuranConvex.ManuscriptActualSupportedRepresentativePointwiseNormalizedForward
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
import TuranConvex.ManuscriptPwsFiniteClosedSupportRepresentative
import TuranConvex.ManuscriptActualInverseOrthogonalCommutation
import TuranConvex.ManuscriptLiteralFourierInverseCandidateDomain
import TuranConvex.ManuscriptRealProjectionEvenSpectrum
import TuranConvex.ManuscriptScaledRealPartSupportedRepresentative
import TuranConvex.ManuscriptBallNormalizedRealRepresentativeLiteralFourier
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_real_radial_profile_supported_inverse_ball_normalized
    {d : ℕ} (Ψ : ℝ → ℂ) (hΨc : Continuous Ψ) (hΨr : ∀ t, conj (Ψ t) = Ψ t)
    (T : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hTΨ : ∀ x, T x = Ψ ‖x‖) (hT : MemLp T 2 volume)
    (hZeros : (manuscript_literalFourier_actual_Lp2_equiv (d+1)).symm (hT.toLp T) =ᵐ[
        (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).restrict {x | 1 < ‖x‖}]
      (fun _ => 0)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := Metric.closedBall (0 : E) 1
    let b := (volume : Measure E).real S
    ∃ U : E → ℂ, tsupport U ⊆ S ∧ Integrable U ∧ MemLp U 2 volume ∧
      (∀ x, (U x).im = 0) ∧
      (∀ L : E ≃ₗᵢ[ℝ] E, (U ∘ L) =ᵐ[volume] U) ∧
      ∀ ξ, compareShapeVariation_manuscriptLiteralFourier U ξ = (b : ℂ) * Ψ ‖ξ‖ := by
  intro E S b
  let α : ℝ := (Real.sqrt ((2*Real.pi)^(d+1)))⁻¹
  let v := (manuscript_literalFourier_actual_Lp2_equiv (d+1)).symm (hT.toLp T)
  let G := S.indicator (fun x => v x)
  have hS : Sᶜ = {x : E | 1 < ‖x‖} := by
    ext x
    change (¬ dist x 0 ≤ 1) ↔ 1 < ‖x‖
    rw [dist_zero_right, not_le]
  have hV : (fun x => v x) =ᵐ[(volume : Measure E).restrict Sᶜ] (fun _ => 0) := by
    rw [hS]
    exact hZeros
  obtain ⟨hRep,hSupp,hG₁,hG₂⟩ := manuscript_finite_closed_support_representative S
    Metric.isClosed_closedBall.measurableSet Metric.isClosed_closedBall measure_closedBall_lt_top.ne
    (fun x => v x) (Lp.memLp v) hV
  have hRot (L : E ≃ₗᵢ[ℝ] E) : (G ∘ L) =ᵐ[volume] G := by
    have hET : (T ∘ L) = T := by
      funext x
      change T (L x) = T x
      rw [hTΨ (L x),hTΨ x,L.norm_map]
    exact manuscript_ae_preserving_symmetry_of_representative L.measurePreserving hRep
      (manuscript_actual_inverse_preserves_orthogonal_ae_invariance L T hT
        (Filter.EventuallyEq.of_eq hET))
  have hTC : Continuous T := by
    have H := hΨc.comp (continuous_norm (E := E))
    have hf : T = Ψ ∘ (fun x : E => ‖x‖) := funext hTΨ
    rw [hf]
    exact H
  have hForward (ξ : E) : (α : ℂ) * compareShapeVariation_manuscriptLiteralFourier G ξ = T ξ :=
    manuscript_actual_inverse_representative_normalized_forward_pointwise T G hTC hT hG₁ hG₂ hRep ξ
  have hα : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (Real.sqrt_pos.2 (pow_pos (mul_pos (zero_lt_two : (0 : ℝ) < 2) Real.pi_pos) _)).ne')
  have hEven : Function.Even (compareShapeVariation_manuscriptLiteralFourier G) := by
    intro ξ
    apply mul_left_cancel₀ hα
    rw [hForward (-ξ), hForward ξ, hTΨ (-ξ), hTΨ ξ, norm_neg]
  have hProj := manuscript_literalFourier_real_projection_of_even_spectrum G hG₁
    (manuscript_integrable_conj hG₁) hEven
  obtain ⟨hU,hU₁,hU₂,hReal,hInvariant⟩ :=
    manuscript_scaled_real_part_supported_representative G (b*α) hSupp hG₁ hG₂ hRot
  refine ⟨_,hU,hU₁,hU₂,hReal,hInvariant,?_⟩
  intro ξ
  have H := manuscript_ball_normalized_real_representative_literal_fourier G T b α hForward hProj ξ
  have hRe (t : ℝ) : ((Ψ t).re : ℂ) = Ψ t := by
    have hI := congrArg Complex.im (hΨr t)
    rw [Complex.conj_im] at hI
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im]
      linarith only [hI]
  rw [hTΨ ξ,hRe] at H
  exact H

end TuranConvex
