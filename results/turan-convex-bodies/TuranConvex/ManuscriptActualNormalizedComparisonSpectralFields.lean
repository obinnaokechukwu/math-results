module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.ManuscriptComparisonActualWeightedIntegrationFromFields
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TuranConvex.ManuscriptActualOriginalComparisonPolarSpectralGap
import TuranConvex.ManuscriptActualEtaRealSqrtSqControl
import TuranConvex.ManuscriptActualComparisonSupportBounds
import Mathlib.Tactic.NormNum

open MeasureTheory Metric Set
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_actual_normalized_comparison_spectral_fields
    {d : ℕ} (r : ℕ) (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hKE : ∀ x ∈ K, -x ∈ K)
    (hKB : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ K)
    (hKt : K ⊆ closedBall 0 2)
    (hVol : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (q : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ)
    (hq : ∀ j, Measurable (fun θ => q θ j)) (τ : ℝ) (hτ : 0 ≤ τ)
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ) (I : ℝ)
    (hf : Continuous f) (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hfOrigin : (f 0).re = I⁻¹)
    (hF₁ : Integrable (compareShapeVariation_manuscriptLiteralFourier f)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let b := μ.real (closedBall (0 : E) 1)
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := sphere (0 : E) 1
    let e₀ : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let h := fun θ : S => sSup ((fun y => inner ℝ (θ : E) y) '' K)
    let ω := σ.withDensity (fun θ => (Real.toNNReal (((h θ)^(d+1))⁻¹) : ℝ≥0∞))
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ)))
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        ((closedBall (0 : E) 1).indicator (fun _ => (1 : ℂ))) (t • (e₀ : E))
    let P := fun (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e₀ : E))
    let ψ := fun (θ : S) (t : ℝ) => Θ ((t/h θ) • (θ : E))
    let F := compareShapeVariation_manuscriptLiteralFourier f
    let z := fun θ : S => Real.sqrt ((b*κ)*∫ ξ : E, ((ψ θ ‖ξ‖).re-(P θ ‖ξ‖).re)^2 ∂μ)
    let A := fun θ : S => (b*κ)*∫ ξ : E, ‖P θ ‖ξ‖ - ψ θ ‖ξ‖‖^2 ∂μ
    let Q := fun θ : S => (b*κ)*∫ ξ : E,
      (F ((‖ξ‖/h θ) • (θ : E))).re - ((ψ θ ‖ξ‖).re)^2 ∂μ
    let W := fun θ : S => (b*κ)*∫ ξ : E, ((ψ θ ‖ξ‖).re)^2 ∂μ
    let Gap := fun θ : S => (b*κ)*∫ ξ : E,
      |(F ((‖ξ‖/h θ) • (θ : E))).re - ((ψ θ ‖ξ‖).re)^2| ∂μ
    (∀ θ, Real.sqrt ((b*κ) * ∫ ξ : E, ‖P θ ‖ξ‖-Φ ‖ξ‖‖^2 ∂μ) ≤ τ) →
    (∫ θ, Gap θ ∂ω) = (b*κ)*∫ ξ : E, |(F ξ).re-((Θ ξ).re)^2| ∂μ ∧
    ∀ B Γ : S → ℝ, Integrable B ω → Integrable Γ ω →
      ManuscriptIntegratedComparisonFields ω Q B Γ z W Gap b I (μ.real K) (∫ θ, A θ ∂ω) := by
  intro E μ b κ ν σ S e₀ h ω Θ Φ P ψ F z A Q W Gap hNorm
  obtain ⟨hHC,hHB⟩ := manuscript_actual_comparison_support_bounds K hK hKB hKt
  have hHpos (θ : S) : 0 < h θ := lt_of_lt_of_le (by norm_num) (hHB θ).1
  obtain ⟨hQI,hQInt,hWI,hWInt,hGapI,hGapInt⟩ :=
    manuscript_actual_original_comparison_polar_spectral_gap K hK hKE hVol f hf
      hf₁ hf₂ hF₁ h hHC hHpos
  have hQInt' : (∫ θ, Q θ ∂ω) = b/I - b/(μ.real K) := by
    change _ = b*(I⁻¹) - b/(μ.real K)
    rw [← hfOrigin]
    exact hQInt
  obtain ⟨hz,hzUpper⟩ := manuscript_actual_eta_real_sqrt_sq_control r K hK hKB hKt q hq τ hτ hNorm
  have hκ : 0 ≤ b*κ := mul_nonneg ENNReal.toReal_nonneg
    (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _))
  refine ⟨hGapInt,?_⟩
  intro B Γ hBI hΓI
  exact ⟨hQI,hBI,hΓI,hz,hWI,hGapI,
    (ae_of_all _ fun θ => mul_nonneg hκ (integral_nonneg fun _ => sq_nonneg _)),
    hQInt',hWInt,hzUpper⟩

end TuranConvex
