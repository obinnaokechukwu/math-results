module
public import TuranConvex.ManuscriptRealTuranAdmissible
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalCompetitiveComparison
import TuranConvex.ManuscriptActualIndicatorCompetitorAttainsBodyVolume
import TuranConvex.ManuscriptActualRealPDLiteralFourierIntegrableMass
import TuranConvex.ManuscriptActualCompetitiveSupportedVolumeBounds
import TuranConvex.ManuscriptFiniteComparisonSupremumValue
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.NormNum

open MeasureTheory Set Metric
open scoped ENNReal Pointwise ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_original_finite_moment_comparison (d r : ℕ) :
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
    let h := fun (X : Set E) (θ : S) => sSup ((fun y => inner ℝ (θ : E) y) '' X)
    let ω := fun X : Set E => σ.withDensity (fun θ => (Real.toNNReal (((h X θ)^(d+1))⁻¹) : ℝ≥0∞))
    let Θ := fun X : Set E => compareShapeVariation_manuscriptLiteralFourier
      (X.indicator (fun _ : E => (↑((μ.real X)⁻¹) : ℂ)))
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        ((closedBall (0 : E) 1).indicator (fun _ => (1 : ℂ))) (t • (e₀ : E))
    ∃ Cτ Cε Cstar : ℝ, 0 ≤ Cτ ∧ 0 ≤ Cε ∧ 0 ≤ Cstar ∧
      ∀ (K L : Set E), IsCompact K → IsCompact L → Convex ℝ K →
        (∀ x ∈ K, -x ∈ K) → (∀ x ∈ L, -x ∈ L) →
        closedBall (0 : E) (1/2) ⊆ K → K ⊆ closedBall 0 2 →
        closedBall (0 : E) (1/2) ⊆ L → L ⊆ closedBall 0 2 →
      ∀ (q : S → Fin (r+1) → ℝ), (∀ j, Measurable (fun θ => q θ j)) →
      ∀ (τ δ : ℝ), 0 ≤ τ → (∀ θ, |h K θ-h L θ| ≤ δ) →
      let P := fun (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
        compareShapeVariation_manuscriptLiteralFourier
          (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e₀ : E))
      let A := fun (X : Set E) (θ : S) => (b*κ) * ∫ ξ : E,
        ‖P θ ‖ξ‖ - Θ X ((‖ξ‖ / h X θ) • (θ : E))‖^2 ∂μ
      let ε := Real.sqrt (∫ θ, A L θ ∂ω L)+τ*δ
      let ℰ := 4*(∫ θ, A K θ ∂ω K) + Cstar*ε^2
      (∀ θ, Real.sqrt ((b*κ) * ∫ ξ : E, ‖P θ ‖ξ‖-Φ ‖ξ‖‖^2 ∂μ) ≤ τ) →
      Cτ*τ ≤ (1 : ℝ)/8 → Cε*ε ≤ (1 : ℝ)/8 →
      let T := manuscriptRealTuranValue K
      0 ≤ b/(μ.real K)-b/T ∧ b/(μ.real K)-b/T ≤ ℰ ∧
      ∀ f : E → ℝ, ManuscriptRealTuranAdmissible K f → μ.real K ≤ ∫ x, f x →
        let F := compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ))
        let CK := fun x : E => ((μ.real K : ℂ)⁻¹) *
          compareShapeVariation_literalAutocorrelation (K.indicator (fun _ : E => (1 : ℂ))) x
        let dK := κ * ∫ ξ : E, ‖F ξ - compareShapeVariation_manuscriptLiteralFourier CK ξ‖ ∂μ
        let M := (2 : ℝ)^(d+1)
        dK ≤ (M^2*(4*Real.sqrt M+5))*(Real.sqrt ℰ+ℰ) := by
  intro E μ b κ ν σ S e₀ h ω Θ Φ
  obtain ⟨Cτ,Cε,Cstar,hCτ,hCε,hCstar,hCmp⟩ := manuscript_actual_original_competitive_comparison d r
  refine ⟨Cτ,Cε,Cstar,hCτ,hCε,hCstar,?_⟩
  intro K L hK hL hKConv hKE hLE hKB hKt hLB hLt q hq τ δ hτ hδ P A ε ℰ hNorm hSmallτ hSmallε T
  have hHalfP : 0 < μ.real (closedBall (0 : E) (1/2)) := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) (by norm_num : (0 : ℝ) < 1/2)).ne'
    ((isCompact_closedBall (0 : E) (1/2)).measure_lt_top (μ := μ)).ne
  have hVol : 0 < μ.real K :=
    hHalfP.trans_le (measureReal_mono (μ := μ) hKB (hK.measure_lt_top (μ := μ)).ne)
  have hBase := manuscript_actual_indicator_competitor_attains_body_volume K hK hKConv hKE hVol
  have hMasses : BddAbove (manuscriptRealTuranMasses K) := by
    refine ⟨((2 : ℝ)^(d+1))^2*b,?_⟩
    intro I hI
    obtain ⟨f,hf,hEq⟩ := hI
    have hc := manuscript_turan_admissible_has_compact_support K hK f hf
    obtain ⟨hfc,hPD,hf0,hSupp⟩ := hf
    have hbF := (manuscript_real_positive_definite_even_abs_le_one f hPD hf0).2
    have hOne (x : E) : f x ≤ 1 := (le_abs_self _).trans (hbF x)
    obtain ⟨_,hVolB⟩ := manuscript_actual_competitive_supported_volume_bounds
      K hK hKB hKt f (hfc.integrable_of_hasCompactSupport hc) hSupp hOne
    exact hEq ▸ hVolB
  have hAll (f : E → ℝ) (hf : ManuscriptRealTuranAdmissible K f) (hI : μ.real K ≤ ∫ x, f x) := by
    have hc := manuscript_turan_admissible_has_compact_support K hK f hf
    obtain ⟨hfc,hPD,hf0,hSupp⟩ := hf
    have hfI : Integrable f (volume : Measure E) := hfc.integrable_of_hasCompactSupport hc
    have hbF := (manuscript_real_positive_definite_even_abs_le_one f hPD hf0).2
    have hOne (x : E) : f x ≤ 1 := (le_abs_self _).trans (hbF x)
    obtain ⟨hFE,hFR,hFP,hFI,_⟩ :=
      manuscript_actual_real_PD_literal_fourier_integrable_mass f hfc hfI hf0 hPD
    exact hCmp K L hK hL hKE hLE hKB hKt hLB hLt hVol q hq τ δ hτ hδ hNorm hSmallτ hSmallε
      f hfc hc hSupp hf0 hOne hI hFI hFR hFP hFE
  have hAbove : ∀ I ∈ manuscriptRealTuranMasses K, μ.real K ≤ I → b/(μ.real K)-b/I ≤ ℰ := by
    intro I hI hC
    obtain ⟨f,hf,hEq⟩ := hI
    have hc : μ.real K ≤ ∫ x, f x := by rw [hEq]; exact hC
    have H := hAll f hf hc
    simpa only [hEq] using H.2.1
  have hℰ : 0 ≤ ℰ := by
    obtain ⟨f,hf,hEq⟩ := hBase
    have hc : μ.real K ≤ ∫ x, f x := by rw [hEq]
    have H := hAll f hf hc
    exact H.1.trans H.2.1
  have hb : 0 < b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
    ((isCompact_closedBall (0 : E) 1).measure_lt_top (μ := μ)).ne
  obtain ⟨hP,hB⟩ := manuscript_finite_comparison_supremum_value
    (manuscriptRealTuranMasses K) (μ.real K) b ℰ hVol hb hℰ hMasses hBase hAbove
  exact ⟨hP,hB,fun f hf hI => (hAll f hf hI).2.2⟩

end TuranConvex
