module
public import TuranConvex.ManuscriptActualGoodLineSameBallDiscrepancyAE
public import TuranConvex.ManuscriptScalarL1ConvolutionAndFourier
import TuranConvex.ManuscriptActualEvenLineCarrierTraceEqualsLiteralEvenFactor

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace TuranConvex

public theorem manuscript_actual_good_line_literal_discrepancy_representative_ae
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
        ∃ D : E → ℂ, tsupport D ⊆ S ∧ Integrable D ∧ MemLp D 2 μ ∧
          (∀ x, (D x).im = 0) ∧
          (∀ L : E ≃ₗᵢ[ℝ] E, (D ∘ L) =ᵐ[μ] D) ∧ (∫ x, D x ∂μ) = 0 ∧
          ∀ ξ, compareShapeVariation_manuscriptLiteralFourier D ξ =
            (b : ℂ) * (a ‖ξ‖ - Θ ((‖ξ‖/h θ) • (θ : E))) := by
  intro E μ ν σ S b Θ h F hF₁ hF₀ hFreal hFnonneg hFe
  have H := manuscript_actual_good_line_same_ball_discrepancy_representative_ae
    K hK hSym hb hh f hf hComp hSupp hF₁ hF₀ hFreal hFnonneg hFe
  filter_upwards [H] with θ Hθ
  obtain ⟨g,hgS,hg₁,hg₂,hg0,hgF,D,hDS,hD₁,hD₂,hDR,hDL,hD0,hDF⟩ := Hθ
  let T := manuscript_pws_carrier_real_trace (manuscript_boas_kac_even_radial_carrier (d+1) g)
  let c := manuscript_scalar_negative_fourier g
  let a := fun t => (((c t+c (-t))/2 : ℂ).re : ℂ)
  have hTa (ξ : E) : ((T ξ).re : ℂ) = a ‖ξ‖ :=
    congrArg (fun z : ℂ => ((z.re : ℝ) : ℂ))
      (manuscript_actual_even_line_carrier_trace_equals_literal_even_factor (d+1) g hg₁ hgS ξ)
  refine ⟨g,hgS,hg₁,hg₂,hg0,hgF,D,hDS,hD₁,hD₂,hDR,hDL,hD0,?_⟩
  intro ξ
  have h : compareShapeVariation_manuscriptLiteralFourier D ξ =
      (b : ℂ) * (((T ξ).re : ℂ) - Θ ((‖ξ‖ / h θ) • (θ : E))) := hDF ξ
  rw [hTa] at h
  exact h

end TuranConvex
