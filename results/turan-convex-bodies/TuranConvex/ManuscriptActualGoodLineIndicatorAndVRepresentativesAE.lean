module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualCommonVProfileRadialBallRepresentativeAE
import TuranConvex.ManuscriptActualIndicatorProfileRealBallNormalizedAEExport
import TuranConvex.ManuscriptActualNormalizedIndicatorEvenRealUnitMass
import TuranConvex.ManuscriptActualRealEvenFourierTrace

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_actual_good_line_indicator_and_V_representatives_ae
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hHalf : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (hh : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' K))
    (V : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hVE : Function.Even V)
    (hVS : tsupport V ⊆ ball 0 (1/2))
    (hVI : Integrable V) (hV₂ : MemLp (fun x => (V x : ℂ)) 2 volume)
    (hV0 : (∫ x, V x) = 0) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := closedBall (0 : E) 1
    let b := μ.real S
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ)))
    let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' K)
    let Vhat := compareShapeVariation_manuscriptLiteralFourier (fun x => (V x : ℂ))
    ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      let ψ := fun t : ℝ => Θ ((t / h θ) • (θ : E))
      let v := fun t : ℝ => Vhat ((t / h θ) • (θ : E))
      ψ 0 = 1 ∧ v 0 = 0 ∧ (∀ t, (ψ t).im = 0) ∧ Function.Even ψ ∧ Function.Even v ∧
      ∃ Uψ Uv : E → ℂ,
        tsupport Uψ ⊆ S ∧ tsupport Uv ⊆ S ∧ Integrable Uψ μ ∧ Integrable Uv μ ∧
        MemLp Uψ 2 μ ∧ MemLp Uv 2 μ ∧ (∀ x, (Uψ x).im = 0) ∧
        (∀ L : E ≃ₗᵢ[ℝ] E, (Uψ ∘ L) =ᵐ[μ] Uψ) ∧
        (∀ L : E ≃ₗᵢ[ℝ] E, (Uv ∘ L) =ᵐ[μ] Uv) ∧
        (∀ ξ, compareShapeVariation_manuscriptLiteralFourier Uψ ξ = (b : ℂ)*ψ ‖ξ‖) ∧
        (∀ ξ, compareShapeVariation_manuscriptLiteralFourier Uv ξ = (b : ℂ)*v ‖ξ‖) := by
  intro E μ ν σ S b Θ h Vhat
  have hVP := manuscript_actual_common_V_profile_radial_ball_representative_ae
    K hK hSym hHalf hh V hVE hVS hVI hV₂
  have hPP := manuscript_actual_indicator_profile_real_ball_normalized_ae_export K hK hSym hb hh
  obtain ⟨hVEven,_hVReal,hVOrigin⟩ := manuscript_actual_real_even_Fourier_trace V hVE
  obtain ⟨_,_,hΘ0,hΘE,hΘR⟩ := manuscript_actual_normalized_indicator_volume_phase_and_symmetry K hK hSym hb
  filter_upwards [hVP,hPP] with θ hVθ hPθ
  obtain ⟨Uv,hUvS,hUv₁,hUv₂,_hUvR,hUvL,hUvF⟩ := hVθ
  obtain ⟨Uψ,hUψS,hUψ₁,hUψ₂,hUψR,hUψL,_hUψ0,hUψF⟩ := hPθ
  let ψ := fun t : ℝ => Θ ((t / h θ) • (θ : E))
  let v := fun t : ℝ => Vhat ((t / h θ) • (θ : E))
  have hψ0 : ψ 0 = 1 := by
    change Θ ((0 / h θ) • (θ : E)) = _
    rw [zero_div,zero_smul]
    exact hΘ0
  have hv0 : v 0 = 0 := by
    change Vhat ((0 / h θ) • (θ : E)) = _
    rw [zero_div,zero_smul]
    change Vhat 0 = ((0 : ℝ) : ℂ)
    rw [← hV0]
    exact hVOrigin
  have hψR (t : ℝ) : (ψ t).im = 0 :=
    Complex.conj_eq_iff_im.mp (hΘR ((t/h θ) • (θ : E)))
  have hψE : Function.Even ψ := by
    intro t
    change Θ (((-t) / h θ) • (θ : E)) = Θ ((t / h θ) • (θ : E))
    rw [neg_div,neg_smul]
    exact hΘE _
  have hvE : Function.Even v := by
    intro t
    change Vhat (((-t) / h θ) • (θ : E)) = Vhat ((t / h θ) • (θ : E))
    rw [neg_div,neg_smul]
    exact hVEven _
  exact ⟨hψ0,hv0,hψR,hψE,hvE,Uψ,Uv,hUψS,hUvS,hUψ₁,hUv₁,hUψ₂,hUv₂,hUψR,
    hUψL,hUvL,hUψF,hUvF⟩

end TuranConvex
