module
public import TuranConvex.ManuscriptActualGoodLineLiteralDiscrepancyL1AE
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Analytic.Basic
import TuranConvex.ManuscriptActualUnitBallDiscrepancyNormalizedProfileDensity
import TuranConvex.ManuscriptUnitCompactProfileAnalyticJets
import TuranConvex.ManuscriptActualNormalizedIndicatorEvenRealUnitMass

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace TuranConvex

public theorem manuscript_actual_good_line_discrepancy_analytic_jets_ae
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
        let u := fun t : ℝ => a t - ψ t
        AnalyticAt ℝ u 0 ∧ ∀ n, ‖iteratedDeriv n u 0‖ ≤ Real.sqrt η := by
  intro E μ ν σ S b Θ h F hF₁ hF₀ hFreal hFnonneg hFe
  have H := manuscript_actual_good_line_literal_discrepancy_L1_ae
    K hK hSym hb hh f hf hComp hSupp hF₁ hF₀ hFreal hFnonneg hFe
  have hΘEven : Function.Even Θ :=
    (manuscript_actual_normalized_indicator_volume_phase_and_symmetry K hK hSym hb).2.2.2.1
  filter_upwards [H] with θ Hθ
  obtain ⟨g,hgS,hg₁,hg₂,hg0,hgF,D,hDS,hD₁,hD₂,hDR,hDL,hD0,hE,hL,hDF⟩ := Hθ
  let c := manuscript_scalar_negative_fourier g
  let a := fun t => (((c t+c (-t))/2 : ℂ).re : ℂ)
  let ψ := fun t : ℝ => Θ ((t/h θ) • (θ : E))
  let R := fun t : ℝ => F ((t/h θ) • (θ : E)) - (a t)^2 + (a t - ψ t)^2
  let κ := ((2*Real.pi)^(d+1))⁻¹
  let η := (b*κ) * (((↑(d+1) : ℝ)*b) * ∫ t in Ioi (0 : ℝ), t^d * ‖R t‖)
  let u := fun t : ℝ => a t - ψ t
  have hEven (t : ℝ) : u (-t) = u t := by
    have ha : a (-t) = a t := by
      change (((c (-t)+c (-(-t)))/2 : ℂ).re : ℂ) = (((c t+c (-t))/2 : ℂ).re : ℂ)
      rw [neg_neg,add_comm (c (-t)) (c t)]
    have hψ : ψ (-t) = ψ t := by
      change Θ (((-t)/h θ) • (θ : E)) = Θ ((t/h θ) • (θ : E))
      rw [neg_div,neg_smul]
      exact hΘEven _
    change a (-t) - ψ (-t) = a t - ψ t
    rw [ha,hψ]
  have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  obtain ⟨ρ,hρ,hρS,hρNorm,hρFT⟩ :=
    manuscript_actual_unit_ball_discrepancy_normalized_profile_density
      (θ : E) hθ D hD₁ hDS u hEven η hL hDF
  obtain ⟨hA,hJ⟩ := manuscript_unit_compact_profile_analytic_jets ρ hρ hρS
  refine ⟨g,hgS,hg₁,hg₂,hg0,hgF,?_⟩
  change AnalyticAt ℝ u 0 ∧ ∀ n, ‖iteratedDeriv n u 0‖ ≤ Real.sqrt η
  rw [← hρFT]
  exact ⟨hA,fun n => (hJ n).trans hρNorm⟩

end TuranConvex
