module
public import TuranConvex.ManuscriptActualIndicatorProfileRadialInverseSupportedAE
public import TuranConvex.ManuscriptActualRealRadialProfileInverseBallNormalized
import TuranConvex.ManuscriptActualNormalizedIndicatorEvenRealUnitMass
import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded

open MeasureTheory Set Metric
open scoped ENNReal ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_indicator_profile_real_ball_normalized_ae
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (hh : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' K)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := closedBall (0 : E) 1
    let b := μ.real S
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ)))
    let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' K)
    ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      ∃ U : E → ℂ, tsupport U ⊆ S ∧ Integrable U ∧ MemLp U 2 μ ∧
        (∀ x, (U x).im = 0) ∧
        (∀ L : E ≃ₗᵢ[ℝ] E, (U ∘ L) =ᵐ[μ] U) ∧
        (∫ x, U x ∂μ) = (b : ℂ) ∧
        ∀ ξ, compareShapeVariation_manuscriptLiteralFourier U ξ =
          (b : ℂ) * Θ ((‖ξ‖ / h θ) • (θ : E)) := by
  intro E μ ν σ S b Θ h
  let f : E → ℂ := K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ))
  obtain ⟨hf,_,hΘ0,_,hΘreal⟩ :=
    manuscript_actual_normalized_indicator_volume_phase_and_symmetry K hK hSym hb
  have hΘc : Continuous Θ := (compareShapeVariation_literalFourier_continuous_bounded f hf).1
  have H := manuscript_actual_indicator_profile_radial_inverse_supported_ae K hK hSym hb hh
  filter_upwards [H] with θ hθ
  let Ψ (t : ℝ) := Θ ((t / h θ) • (θ : E))
  obtain ⟨A,hTΨ,hT,hZero⟩ := hθ
  have hS : Continuous (fun t : ℝ => t / h θ) :=
    (continuous_id : Continuous (id : ℝ → ℝ)).div_const (h θ)
  have hRay : Continuous (fun t : ℝ => (t / h θ) • (θ : E)) :=
    hS.smul (continuous_const : Continuous (fun _ : ℝ => (θ : E)))
  have hΨc : Continuous Ψ := hΘc.comp hRay
  have hΨr : ∀ t, conj (Ψ t) = Ψ t := fun t => hΘreal ((t / h θ) • (θ : E))
  obtain ⟨U,hSupp,hU₁,hU₂,hUreal,hUrot,hUhat⟩ :=
    manuscript_actual_real_radial_profile_supported_inverse_ball_normalized
      Ψ hΨc hΨr (manuscript_pws_carrier_real_trace A) hTΨ hT hZero
  refine ⟨U,hSupp,hU₁,hU₂,hUreal,hUrot,?_,hUhat⟩
  have h0 := hUhat (0 : E)
  have hψ0 : Ψ ‖(0 : E)‖ = 1 := by
    change Θ ((‖(0:E)‖ / h θ) • (θ : E)) = 1
    rw [norm_zero, zero_div, zero_smul]
    exact (show Θ (0 : E) = 1 from hΘ0)
  rw [hψ0,mul_one] at h0
  change (∫ x : E, Complex.exp ((↑(-inner ℝ x (0:E)) : ℂ)*Complex.I)*U x ∂μ) = _ at h0
  simpa only [inner_zero_right,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] using h0

end TuranConvex
