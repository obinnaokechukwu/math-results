module
public import TuranConvex.ManuscriptActualGoodLineLiteralDiscrepancyAE
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalGoodLineResidualWeightedDomainAEExport
import TuranConvex.ManuscriptLiteralRayParsevalEnergy

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace TuranConvex

public theorem manuscript_actual_good_line_literal_discrepancy_energy_ae
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (hh : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K) :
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
        ∃ D : E → ℂ, tsupport D ⊆ S ∧ Integrable D ∧ MemLp D 2 μ ∧
          (∀ x, (D x).im = 0) ∧
          (∀ L : E ≃ₗᵢ[ℝ] E, (D ∘ L) =ᵐ[μ] D) ∧ (∫ x, D x ∂μ) = 0 ∧
          (∫ x, ‖D x‖^2) ≤ b*η ∧
          ∀ ξ, compareShapeVariation_manuscriptLiteralFourier D ξ =
            (b : ℂ) * (a ‖ξ‖ - Θ ((‖ξ‖/h θ) • (θ : E))) := by
  intro E μ ν σ S b Θ h F hF₁ hF₀ hFreal hFnonneg hFe
  have hD := manuscript_actual_good_line_literal_discrepancy_representative_ae
    K hK hSym hb hh f hf hComp hSupp hF₁ hF₀ hFreal hFnonneg hFe
  have hf₁ : Integrable f := hf.integrable_of_hasCompactSupport hComp
  have hR := manuscript_actual_original_good_line_residual_weighted_domain_ae_export
    K hK hSym hb hh f hf₁ hF₁ hFe
  filter_upwards [hD,hR] with θ hDθ hRθ
  obtain ⟨g,hgS,hg₁,hg₂,hg0,hgF,D,hDS,hD₁,hD₂,hDR,hDL,hD0,hDF⟩ := hDθ
  let c := manuscript_scalar_negative_fourier g
  let a := fun t => (((c t+c (-t))/2 : ℂ).re : ℂ)
  let ψ := fun t : ℝ => Θ ((t/h θ) • (θ : E))
  let R := fun t : ℝ => F ((t/h θ) • (θ : E)) - (a t)^2 + (a t - ψ t)^2
  have hgF' : ∀ t, F ((t/h θ) • (θ : E)) = ((‖c t‖^2 : ℝ) : ℂ) := hgF
  have hW : Integrable R ∧ Integrable (fun t : ℝ => |t|^d * ‖R t‖) ∧
      ∀ t, ‖a t - ψ t‖^2 ≤ ‖R t‖ := hRθ g hg₁ hgF'
  have H := manuscript_literal_ray_parseval_energy D hD₁ hD₂
    (fun t => a t - ψ t) R hDF hW.2.1 hW.2.2
  exact ⟨g,hgS,hg₁,hg₂,hg0,hgF,D,hDS,hD₁,hD₂,hDR,hDL,hD0,H,hDF⟩

end TuranConvex
