module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualNormalizedIndicatorLiteralFourierSquareMass
import TuranConvex.ManuscriptActualAmbientLiteralFourierInversionOrigin
import TuranConvex.ManuscriptActualWeightedPolarRadialProfileIntegral
import TuranConvex.ManuscriptActualNormalizedIndicatorEvenRealUnitMass
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Metric
open scoped ENNReal ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_original_comparison_polar_spectral_gap
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ) (hfC : Continuous f)
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hF₁ : Integrable (compareShapeVariation_manuscriptLiteralFourier f))
    (h : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (hC : Continuous h) (hh : ∀ θ, 0 < h θ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let b := μ.real (closedBall (0 : E) 1)
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ)))
    let F := compareShapeVariation_manuscriptLiteralFourier f
    let omegaK := σ.withDensity (fun θ => (Real.toNNReal (((h θ)^(d+1))⁻¹) : ℝ≥0∞))
    let q := fun θ : sphere (0 : E) 1 => (b*κ) * ∫ ξ : E,
      (F ((‖ξ‖ / h θ) • (θ : E))).re - ((Θ ((‖ξ‖ / h θ) • (θ : E))).re)^2
    let Wψ := fun θ : sphere (0 : E) 1 => (b*κ) * ∫ ξ : E,
      ((Θ ((‖ξ‖ / h θ) • (θ : E))).re)^2
    let A := fun θ : sphere (0 : E) 1 => (b*κ) * ∫ ξ : E,
      |(F ((‖ξ‖ / h θ) • (θ : E))).re - ((Θ ((‖ξ‖ / h θ) • (θ : E))).re)^2|
    Integrable q omegaK ∧ (∫ θ, q θ ∂omegaK) = b*(f 0).re - b/(μ.real K) ∧
    Integrable Wψ omegaK ∧ (∫ θ, Wψ θ ∂omegaK) = b/(μ.real K) ∧
    Integrable A omegaK ∧ (∫ θ, A θ ∂omegaK) =
      (b*κ) * ∫ ξ : E, |(F ξ).re-((Θ ξ).re)^2| := by
  intro E μ ν σ b κ Θ F omegaK q Wψ A
  let G := fun x : E => (F x).re - ((Θ x).re)^2
  obtain ⟨hThetaI,hThetaMass⟩ :=
    manuscript_actual_normalized_indicator_literal_Fourier_square_mass K hK hb
  obtain ⟨_,_,_,_,hThetaR⟩ :=
    manuscript_actual_normalized_indicator_volume_phase_and_symmetry K hK hSym hb
  have hTheta2 (ξ : E) : ‖Θ ξ‖^2 = ((Θ ξ).re)^2 := by
    have hReal : (((Θ ξ).re : ℝ) : ℂ) = Θ ξ := Complex.conj_eq_iff_re.mp (hThetaR ξ)
    calc
      ‖Θ ξ‖^2 = ‖((Θ ξ).re : ℂ)‖^2 := congrArg (fun z : ℂ => ‖z‖^2) hReal.symm
      _ = ((Θ ξ).re)^2 := by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hTI : Integrable (fun x : E => ((Θ x).re)^2) μ :=
    hThetaI.congr (ae_of_all μ hTheta2)
  have hGI : Integrable G μ := hF₁.re.sub hTI
  have hPolar (g : E → ℝ) (hg : Integrable g μ) :
      let p := fun θ : sphere (0 : E) 1 =>
        (b*κ) * ∫ x : E, g ((‖x‖ / h θ) • (θ : E))
      Integrable p omegaK ∧ (∫ θ, p θ ∂omegaK) = (b*κ) * ∫ x, g x ∂μ := by
    intro p
    let gc := fun x : E => (g x : ℂ)
    let L := fun θ : sphere (0 : E) 1 => ∫ x : E, gc ((‖x‖ / h θ) • (θ : E))
    obtain ⟨hLI,hL⟩ := manuscript_actual_weighted_polar_radial_profile_integral gc hg.ofReal h hC hh
    have hp : p = fun θ => (b*κ)*(L θ).re := by
      funext θ
      have H : (L θ) = ((∫ x : E, g ((‖x‖ / h θ) • (θ : E)) : ℝ) : ℂ) :=
        integral_complex_ofReal
      change (b*κ) * (∫ x : E, g ((‖x‖ / h θ) • (θ : E))) = (b*κ)*(L θ).re
      rw [H,Complex.ofReal_re]
    have hR : (∫ θ, (L θ).re ∂omegaK) = ∫ x, g x ∂μ := by
      have H := integral_re (𝕜 := ℂ) hLI
      change (∫ θ, (L θ).re ∂omegaK) = (∫ θ, L θ ∂omegaK).re at H
      rw [hL,integral_complex_ofReal,Complex.ofReal_re] at H
      exact H
    rw [hp]
    exact ⟨hLI.re.const_mul (b*κ),by rw [integral_const_mul,hR]⟩
  have hOrigin := congrArg Complex.re (manuscript_actual_ambient_literal_fourier_inversion_origin
    f hfC hf₁ hf₂ hF₁)
  change (f 0).re = (((κ : ℝ) : ℂ) * ∫ ξ, F ξ ∂μ).re at hOrigin
  have hFRe := integral_re (𝕜 := ℂ) hF₁
  change (∫ ξ, (F ξ).re ∂μ) = (∫ ξ, F ξ ∂μ).re at hFRe
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← hFRe] at hOrigin
  have hThetaReMass : (b*κ) * ∫ ξ : E, ((Θ ξ).re)^2 ∂μ = b/(μ.real K) :=
    (congrArg (fun t : ℝ => (b*κ)*t)
      (integral_congr_ae (ae_of_all μ hTheta2))).symm.trans hThetaMass
  obtain ⟨hqI,hq⟩ := hPolar G hGI
  obtain ⟨hWI,hW⟩ := hPolar (fun x : E => ((Θ x).re)^2) hTI
  obtain ⟨hAI,hA⟩ := hPolar (fun x : E => |G x|) hGI.abs
  refine ⟨hqI,?_,hWI,hW.trans hThetaReMass,hAI,hA⟩
  change (∫ θ, q θ ∂omegaK) = (b*κ) * ∫ x, G x ∂μ at hq
  rw [hq]
  change (b*κ) * ∫ ξ : E, (F ξ).re-((Θ ξ).re)^2 ∂μ = _
  have hFI : Integrable (fun x : E => (F x).re) μ := hF₁.re
  have hSub : (∫ ξ : E, (F ξ).re-((Θ ξ).re)^2 ∂μ) =
      (∫ ξ : E, (F ξ).re ∂μ) - (∫ ξ : E, ((Θ ξ).re)^2 ∂μ) := integral_sub hFI hTI
  rw [hSub,mul_sub,hThetaReMass,mul_assoc,← hOrigin]

end TuranConvex
