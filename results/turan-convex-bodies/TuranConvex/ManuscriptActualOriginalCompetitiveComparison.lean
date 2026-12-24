module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalNormalizedComparison
import TuranConvex.ManuscriptActualCompetitiveFourierNormalization
import TuranConvex.ManuscriptActualComparisonRestoreLiteralNormalization
import TuranConvex.ManuscriptActualCompetitiveSupportedVolumeBounds
import TuranConvex.ManuscriptFiniteComparisonRestoreNormalization
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.NormNum

open MeasureTheory Set Metric
open scoped ENNReal Pointwise ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_original_competitive_comparison (d r : ℕ) :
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
      ∀ (K L : Set E), IsCompact K → IsCompact L →
        (∀ x ∈ K, -x ∈ K) → (∀ x ∈ L, -x ∈ L) →
        closedBall (0 : E) (1/2) ⊆ K → K ⊆ closedBall 0 2 →
        closedBall (0 : E) (1/2) ⊆ L → L ⊆ closedBall 0 2 →
        0 < μ.real K →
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
      ∀ f : E → ℝ, Continuous f → HasCompactSupport f →
        Function.support f ⊆ (2 : ℝ) • K → f 0 = 1 → (∀ x, f x ≤ 1) →
      let I := ∫ x, f x
      μ.real K ≤ I →
      let F := compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ))
      Integrable F μ → (∀ ξ, (F ξ).im = 0) → (∀ ξ, 0 ≤ (F ξ).re) → Function.Even F →
      let CK := fun x : E => ((μ.real K : ℂ)⁻¹) *
        compareShapeVariation_literalAutocorrelation (K.indicator (fun _ : E => (1 : ℂ))) x
      let dK := κ * ∫ ξ : E, ‖F ξ - compareShapeVariation_manuscriptLiteralFourier CK ξ‖ ∂μ
      let M := (2 : ℝ)^(d+1)
      0 ≤ b/(μ.real K)-b/I ∧ b/(μ.real K)-b/I ≤ ℰ ∧
        dK ≤ (M^2*(4*Real.sqrt M+5))*(Real.sqrt ℰ+ℰ) := by
  intro E μ b κ ν σ S e₀ h ω Θ Φ
  obtain ⟨Cτ,Cε,Cstar,hCτ,hCε,hCstar,hCmp⟩ := manuscript_actual_original_normalized_comparison d r
  refine ⟨Cτ,Cε,Cstar,hCτ,hCε,hCstar,?_⟩
  intro K L hK hL hKE hLE hKB hKt hLB hLt hVol q hq τ δ hτ hδ P A ε ℰ hNorm hSmallτ hSmallε
    f hf hComp hfSupp hf0 hOne I hI F hFL1 hFReal hFPos hFE CK dK M
  have hIp : 0 < I := hVol.trans_le hI
  let fN := fun x : E => ((I⁻¹ : ℝ) : ℂ)*(f x : ℂ)
  obtain ⟨hNC,hNComp,hN₂,hNSupp,hN0,hNFL1,hNF0,hNFR,hNFP,hNFE,hRestore⟩ :=
    manuscript_actual_competitive_fourier_normalization f hf hComp hf0 hIp hFL1 hFReal hFPos hFE
  let FN := compareShapeVariation_manuscriptLiteralFourier fN
  obtain ⟨hVal0,hVal,hGap⟩ := hCmp K L hK hL hKE hLE hKB hKt hLB hLt hVol q hq τ δ hτ hδ
    hNorm hSmallτ hSmallε fN I hNC hNComp hN₂ (hNSupp.trans hfSupp) hI hN0 hNFL1 hNF0 hNFR hNFP hNFE
  have hℰ : 0 ≤ ℰ := hVal0.trans hVal
  let Gap := (b*κ)*(∫ ξ : E, |(FN ξ).re-((Θ K ξ).re)^2| ∂μ)
  have hTri0 := manuscript_actual_comparison_restore_literal_normalization K hK hKE hVol fN I hI hNFL1 hNFR
  have hTri : dK ≤ (I/b)*Gap + I/(μ.real K) - 1 := by
    change κ * (∫ ξ : E, ‖compareShapeVariation_manuscriptLiteralFourier
      (fun x => (I : ℂ)*fN x) ξ - compareShapeVariation_manuscriptLiteralFourier CK ξ‖ ∂μ) ≤ _ at hTri0
    rw [hRestore] at hTri0
    exact hTri0
  have hb : 0 < b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
    ((isCompact_closedBall (0 : E) 1).measure_lt_top (μ := μ)).ne
  have hDist := manuscript_finite_comparison_restore_normalization
    b (μ.real K) I ℰ (b/(μ.real K)) Gap dK hb hVol hI hℰ rfl hVal hGap hTri
  obtain ⟨hLo,hHi⟩ := manuscript_actual_competitive_supported_volume_bounds K hK hKB hKt f
    (hf.integrable_of_hasCompactSupport hComp) hfSupp hOne
  have hM : 1 ≤ M := one_le_pow₀ (show (1:ℝ)≤2 by norm_num)
  have hCD := manuscript_finite_comparison_dimensional_constant b (μ.real K) I ℰ M
    hb hVol hI hℰ hLo hHi hM
  exact ⟨hVal0,hVal,hDist.trans hCD⟩

end TuranConvex
