module
public import TuranConvex.ManuscriptActualGoodLineDiscrepancyAnalyticJetsAE
public import TuranConvex.ManuscriptResidualSpectralPlateau
import TuranConvex.ManuscriptActualOriginalGoodLineResidualWeightedDomainAEExport
import TuranConvex.ManuscriptActualOriginalGoodLineWeightedResidualJetBound
import TuranConvex.ManuscriptActualOriginalPhysicalResidualAnalytic
import TuranConvex.ManuscriptActualIndicatorReciprocalAnalyticJetMajorant
import TuranConvex.ManuscriptActualIndicatorProfileAnalyticUnitJets
import TuranConvex.ManuscriptActualNormalizedIndicatorEvenRealUnitMass

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace TuranConvex

public theorem manuscript_actual_good_line_same_factor_residual_jet_inputs
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (hh : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K) (N : ℕ) :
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
        let C := (↑(N+1) : ℝ)*2^N + 1
        let χ := fun s => (manuscript_residual_spectral_plateau s : ℂ)
        let k : ℂ := ↑((2*Real.pi)⁻¹)
        let δ := 1 / (4 * (6 * ‖k‖ + 1))
        let W := ∫ t : ℝ, |t|^d * ‖R t‖
        let M := (‖k‖ * ∫ s : ℝ, ‖χ s‖) * ((2/δ^d)*W)
        (ψ 0 = 1 ∧ AnalyticAt ℝ ψ 0) ∧
        (AnalyticAt ℝ u 0 ∧ ∀ n, ‖iteratedDeriv n u 0‖ ≤ Real.sqrt η) ∧
        (Function.Even R ∧ AnalyticAt ℝ R 0 ∧ ∀ n, ‖iteratedDeriv n R 0‖ ≤ 4^n * M) ∧
        (∀ n ≤ N, ‖iteratedDeriv n (fun t : ℝ => (ψ t)⁻¹) 0‖ ≤ C^n) := by
  intro E μ ν σ S b Θ h F hF₁ hF₀ hFreal hFnonneg hFe
  have hU := manuscript_actual_good_line_discrepancy_analytic_jets_ae
    K hK hSym hb hh f hf hComp hSupp hF₁ hF₀ hFreal hFnonneg hFe
  have hDom := manuscript_actual_original_good_line_residual_weighted_domain_ae_export
    K hK hSym hb hh f (hf.integrable_of_hasCompactSupport hComp) hF₁ hFe
  have hRJ := manuscript_actual_original_good_line_weighted_residual_jet_bound
    K hK hSym hb hh f hf hComp hSupp hF₁ hFe
  have hΘEven : Function.Even Θ :=
    (manuscript_actual_normalized_indicator_volume_phase_and_symmetry K hK hSym hb).2.2.2.1
  filter_upwards [hU,hDom,hRJ] with θ hUθ hDomθ hRJθ
  obtain ⟨g,hgS,hg₁,hg₂,hg0,hgF,hUa,hUj⟩ := hUθ
  let c := manuscript_scalar_negative_fourier g
  let a := fun t => (((c t+c (-t))/2 : ℂ).re : ℂ)
  let ψ := fun t : ℝ => Θ ((t/h θ) • (θ : E))
  let A := fun t : ℝ => F ((t/h θ) • (θ : E))
  let u := fun t : ℝ => a t - ψ t
  let R := fun t : ℝ => A t - (a t)^2 + (u t)^2
  have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  have hhθ : 0 < h θ := hh θ
  have hSq : ∀ t, A t = ((‖c t‖^2 : ℝ) : ℂ) := hgF
  have hRI : Integrable R := (hDomθ g hg₁ hSq).1
  have hRa : AnalyticAt ℝ R 0 :=
    manuscript_actual_original_physical_residual_analytic
      K hK hSym hb (θ : E) hθ hhθ f hf hComp hSupp g hg₁ hgS hRI
  have hRe : Function.Even R := by
    intro t
    have ha : a (-t) = a t := by
      change (((c (-t)+c (-(-t)))/2 : ℂ).re : ℂ) = (((c t+c (-t))/2 : ℂ).re : ℂ)
      rw [neg_neg,add_comm (c (-t)) (c t)]
    have hp : ψ (-t) = ψ t := by
      change Θ (((-t)/h θ) • (θ : E)) = Θ ((t/h θ) • (θ : E))
      rw [neg_div,neg_smul]
      exact hΘEven _
    have hA : A (-t) = A t := by
      change F (((-t)/h θ) • (θ : E)) = F ((t/h θ) • (θ : E))
      rw [neg_div,neg_smul]
      exact hFe _
    change A (-t) - (a (-t))^2 + (a (-t)-ψ (-t))^2 = A t - (a t)^2 + (a t-ψ t)^2
    rw [hA,ha,hp]
  obtain ⟨hψ0,hψA,_⟩ := manuscript_actual_indicator_profile_analytic_unit_jets
    K hK hSym hb (θ : E) hhθ
  have hv := (manuscript_actual_indicator_reciprocal_analytic_jet_majorant
    K hK hSym hb (θ : E) hhθ N).2
  exact ⟨g,hgS,hg₁,hg₂,hg0,hgF,⟨hψ0,hψA⟩,⟨hUa,hUj⟩,
    ⟨hRe,hRa,hRJθ g hg₁ hgS hSq⟩,hv⟩

end TuranConvex
