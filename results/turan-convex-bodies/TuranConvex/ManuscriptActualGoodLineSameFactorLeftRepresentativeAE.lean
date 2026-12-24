module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.ManuscriptScalarNegativeFourierConjReflection
public import TuranConvex.ManuscriptResidualSpectralPlateau
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualGoodLineSameFactorGammaAndMatchedTaylorError
import TuranConvex.ManuscriptActualOriginalGoodLineResidualWeightedDomainAEExport
import TuranConvex.ManuscriptActualSameFactorEvenProfileRadialBallRepresentative
import TuranConvex.ManuscriptActualNormalizedGoodLineRealL1AE

open MeasureTheory Set Metric
open scoped ENNReal Pointwise ComplexConjugate BigOperators

namespace TuranConvex

public theorem manuscript_actual_good_line_same_factor_left_representative_ae
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (hh : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K) (r : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := closedBall (0 : E) 1
    let b := μ.real S
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ)))
    let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' K)
    let F := compareShapeVariation_manuscriptLiteralFourier f
    Integrable F μ → F 0 = 1 → (∀ x, (F x).im = 0) → (∀ x, 0 ≤ (F x).re) → Function.Even F →
    ∀ Vhat : E → ℂ,
    (∀ (θ : sphere (0 : E) 1) (n : ℕ), n ≤ 2*r →
      iteratedDeriv n (fun t : ℝ => Vhat ((t / h θ) • (θ : E))) 0 =
        iteratedDeriv n (fun t : ℝ =>
          (F ((t / h θ) • (θ : E)) - (Θ ((t / h θ) • (θ : E)))^2) /
            (2 * Θ ((t / h θ) • (θ : E)))) 0) →
    ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      ∃ g : ℝ → ℂ, Function.support g ⊆ Icc (-1) 1 ∧ Integrable g ∧ MemLp g 2 volume ∧
        (∫ s : ℝ, g s) = 1 ∧
        (∀ t : ℝ, F ((t/h θ) • (θ : E)) =
          ((‖∫ s : ℝ, g s * Complex.exp ((-(s*t) : ℝ) * Complex.I)‖^2 : ℝ) : ℂ)) ∧
        let c := manuscript_scalar_negative_fourier g
        let a := fun t => (((c t+c (-t))/2 : ℂ).re : ℂ)
        let ψ := fun t : ℝ => Θ ((t/h θ) • (θ : E))
        let R := fun t : ℝ => F ((t/h θ) • (θ : E)) - (a t)^2 + (a t - ψ t)^2
        let κ := ((2*Real.pi)^(d+1))⁻¹
        let η := (b*κ) * (((↑(d+1) : ℝ)*b) * ∫ t in Ioi (0 : ℝ), t^d * ‖R t‖)
        let u := fun t : ℝ => a t - ψ t
        let C := (↑(2*r+1) : ℝ)*2^(2*r) + 1
        let χ := fun s => (manuscript_residual_spectral_plateau s : ℂ)
        let k : ℂ := ↑((2*Real.pi)⁻¹)
        let δ := 1 / (4 * (6 * ‖k‖ + 1))
        let Λ := (b*κ) * ((↑(d+1) : ℝ)*b)
        let KJet := ‖(2 : ℂ)⁻¹‖ * ((4+C)^(2*r) *
          ((‖k‖ * ∫ s : ℝ, ‖χ s‖) * ((2/δ^d)*(2/Λ))))
        let v := fun t : ℝ => Vhat ((t / h θ) • (θ : E))
        let Zθ := fun t : ℝ => (F ((t / h θ) • (θ : E))-(ψ t)^2)/(2*ψ t)
        let Γ := (Finset.range (2*r+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos (2*r))⟩
          (fun n => ‖iteratedDeriv n Zθ 0‖)
        Γ ≤ Real.sqrt η + KJet*η ∧
        (∀ n ≤ 2*r, ‖iteratedDeriv n u 0 - iteratedDeriv n v 0‖ ≤ KJet*η) ∧
        Integrable (fun t : ℝ => |t|^d * ‖R t‖) ∧
        ∃ Ua : E → ℂ, Integrable Ua μ ∧ MemLp Ua 2 μ ∧
          tsupport Ua ⊆ S ∧ (∀ x, (Ua x).im = 0) ∧ (∀ L : E ≃ₗᵢ[ℝ] E, (Ua ∘ L) =ᵐ[μ] Ua) ∧
          (∀ ξ, compareShapeVariation_manuscriptLiteralFourier Ua ξ = (b : ℂ)*a ‖ξ‖) := by
  intro E μ ν σ S b Θ h F hF₁ hF₀ hFreal hFnonneg hFe Vhat hMatch
  have H := manuscript_actual_good_line_same_factor_Gamma_and_matched_Taylor_error_ae
    K hK hSym hb hh f hf hComp hSupp (2*r) hF₁ hF₀ hFreal hFnonneg hFe Vhat hMatch
  have hW := manuscript_integrable_actual_normalized_polar_line_real_ae μ F hF₁ h hh
  have hDim : Module.finrank ℝ E - 1 = d :=
    (congrArg (fun n : ℕ => n - 1)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d+1))).trans (Nat.add_sub_cancel d 1)
  have hDom := manuscript_actual_original_good_line_residual_weighted_domain_ae_export
    K hK hSym hb hh f (hf.integrable_of_hasCompactSupport hComp) hF₁ hFe
  filter_upwards [H,hW,hDom] with θ Hθ hWθ hDomθ
  obtain ⟨g,hgS,hg₁,hg₂,hg0,hgF,hGamma,hJets⟩ := Hθ
  let c := manuscript_scalar_negative_fourier g
  let a := fun t => (((c t+c (-t))/2 : ℂ).re : ℂ)
  let ψ := fun t : ℝ => Θ ((t/h θ) • (θ : E))
  let A := fun t : ℝ => F ((t/h θ) • (θ : E))
  let W := fun t : ℝ => (A t).re
  let u := fun t => a t - ψ t
  let v := fun t : ℝ => Vhat ((t / h θ) • (θ : E))
  have hWE : Function.Even W := by
    intro t
    change (F (((-t)/h θ) • (θ : E))).re = _
    rw [neg_div,neg_smul,hFe]
  have hW₁ : IntegrableOn (fun t : ℝ => t^d * W t) (Ioi 0) := by
    refine IntegrableOn.congr_fun hWθ ?_ measurableSet_Ioi
    intro t _
    change t^(Module.finrank ℝ E - 1) * (F (((h θ)⁻¹*t) • (θ : E))).re =
      t^d * (F ((t/h θ) • (θ : E))).re
    rw [hDim,div_eq_mul_inv,mul_comm t (h θ)⁻¹]
  have hSq (t : ℝ) : ‖c t‖^2 = W t := by
    have h := congrArg Complex.re (hgF t)
    change W t = ((‖c t‖^2 : ℝ) : ℂ).re at h
    rw [Complex.ofReal_re] at h
    exact h.symm
  obtain ⟨Ua,hUaS,hUa₁,hUa₂,hUaR,hUaL,hUaF⟩ :=
    manuscript_actual_same_factor_even_profile_radial_ball_representative d g hg₁ hgS W hWE hW₁ hSq
  let R := fun t : ℝ => A t - (a t)^2 + (u t)^2
  have hSup (t : ℝ) : A t = ((‖c t‖^2 : ℝ) : ℂ) := hgF t
  have hRLine : Integrable (fun t : ℝ => |t|^d * ‖R t‖) := (hDomθ g hg₁ hSup).2.1
  exact ⟨g,hgS,hg₁,hg₂,hg0,hgF,hGamma,hJets,hRLine,Ua,hUa₁,hUa₂,hUaS,hUaR,hUaL,hUaF⟩

end TuranConvex
