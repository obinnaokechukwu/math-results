module
public import TuranConvex.ManuscriptActualGoodLineLiteralDiscrepancyEnergyAE
import TuranConvex.ManuscriptUnitBallDiscrepancyL1Energy

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace TuranConvex

public theorem manuscript_actual_good_line_literal_discrepancy_L1_ae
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
          (∫ x, ‖D x‖^2) ≤ b*η ∧ (∫ x, ‖D x‖) ≤ b * Real.sqrt η ∧
          ∀ ξ, compareShapeVariation_manuscriptLiteralFourier D ξ =
            (b : ℂ) * (a ‖ξ‖ - Θ ((‖ξ‖/h θ) • (θ : E))) := by
  intro E μ ν σ S b Θ h F hF₁ hF₀ hFreal hFnonneg hFe
  have H := manuscript_actual_good_line_literal_discrepancy_energy_ae
    K hK hSym hb hh f hf hComp hSupp hF₁ hF₀ hFreal hFnonneg hFe
  filter_upwards [H] with θ Hθ
  obtain ⟨g,hgS,hg₁,hg₂,hg0,hgF,D,hDS,hD₁,hD₂,hDR,hDL,hD0,hE,hDF⟩ := Hθ
  have hL := manuscript_unit_ball_discrepancy_L1_energy D hDS hD₂ _ hE
  exact ⟨g,hgS,hg₁,hg₂,hg0,hgF,D,hDS,hD₁,hD₂,hDR,hDL,hD0,hE,hL,hDF⟩

end TuranConvex
