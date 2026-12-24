module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalWeightedCommonEvenVExport
import TuranConvex.ManuscriptActualSuppliedVFactorFreeComparisonResidualAE
import TuranConvex.ManuscriptActualNormalizedComparisonSpectralFields
import TuranConvex.ManuscriptActualCommonVWeightedPairingLine827WithEta
import TuranConvex.ManuscriptActualComparisonSupportBounds
import TuranConvex.ManuscriptActualComparisonSphereWeightMassBound
import TuranConvex.ManuscriptComparisonActualWeightedIntegrationFromFields
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped ENNReal Pointwise ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_original_normalized_comparison (d r : ℕ) :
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
      ∀ (f : E → ℂ) (I : ℝ), Continuous f → HasCompactSupport f → MemLp f 2 μ →
        Function.support f ⊆ (2 : ℝ) • K → μ.real K ≤ I → (f 0).re = I⁻¹ →
      let F := compareShapeVariation_manuscriptLiteralFourier f
      Integrable F μ → F 0 = 1 → (∀ ξ, (F ξ).im = 0) → (∀ ξ, 0 ≤ (F ξ).re) → Function.Even F →
        0 ≤ b/(μ.real K)-b/I ∧ b/(μ.real K)-b/I ≤ ℰ ∧
          (b*κ) * (∫ ξ : E, |(F ξ).re-((Θ K ξ).re)^2| ∂μ) ≤
            4*(Real.sqrt (b/(μ.real K))*Real.sqrt ℰ+ℰ) := by
  intro E μ b κ ν σ S e₀ h ω Θ Φ
  obtain ⟨Cτ,D,hCτ,hD,hLocalBound⟩ :=
    manuscript_actual_supplied_V_factor_free_comparison_residual_ae d r e₀
  obtain ⟨CV,hCV,selectV⟩ := manuscript_actual_original_weighted_common_even_V_export d r
  obtain ⟨Cp,hCp,hPair⟩ := manuscript_actual_common_V_weighted_pairing_line827_with_actual_eta d r
  let c := 2*Cp*CV
  let Cε := c*D
  let M := (2 : ℝ)^(d+1)
  let Cstar := M*Cε^2
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg zero_le_two hCp) hCV
  have hM : 0 ≤ M := pow_nonneg zero_le_two _
  refine ⟨Cτ,Cε,Cstar,hCτ,mul_nonneg hc (zero_le_one.trans hD),mul_nonneg hM (sq_nonneg _),?_⟩
  intro K L hK hL hKE hLE hKB hKt hLB hLt hVol q hq τ δ hτ hδ P A ε ℰ hNorm hSmallτ hSmallε
    f I hf hComp hf₂ hfSupp hI hfOrigin F hF₁ hF₀ hFr hFp hFe
  let a := fun θ : S => (b*κ)*∫ ξ : E,
    ((P θ ‖ξ‖-Θ K ((‖ξ‖ / h K θ) • (θ : E))).re)^2 ∂μ
  let ψ := fun (θ : S) (t : ℝ) => Θ K ((t/h K θ) • (θ : E))
  let z := fun θ : S => Real.sqrt ((b*κ)*∫ ξ : E, ((ψ θ ‖ξ‖).re-(P θ ‖ξ‖).re)^2 ∂μ)
  let Q := fun θ : S => (b*κ)*∫ ξ : E,
    (F ((‖ξ‖/h K θ) • (θ : E))).re - ((ψ θ ‖ξ‖).re)^2 ∂μ
  let W := fun θ : S => (b*κ)*∫ ξ : E, ((ψ θ ‖ξ‖).re)^2 ∂μ
  let Gap := fun θ : S => (b*κ)*∫ ξ : E,
    |(F ((‖ξ‖/h K θ) • (θ : E))).re - ((ψ θ ‖ξ‖).re)^2| ∂μ
  let Z := fun x : E => (F x-(Θ K x)^2)/(2*Θ K x)
  let Γ := fun θ : S => (Finset.range (2*r+1)).sup'
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos (2*r))⟩
    (fun n => ‖iteratedDeriv n (fun t : ℝ => Z ((t/h K θ) • (θ : E))) 0‖)
  let s := c*ε
  have hb : 0 < b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
    ((isCompact_closedBall (0 : E) 1).measure_lt_top (μ := μ)).ne
  have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans (hδ e₀)
  have hε : 0 ≤ ε := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hτ hδ₀)
  have hs : 0 ≤ s := mul_nonneg hc hε
  have hsD : s*D ≤ (1 : ℝ)/8 := by
    have H : s*D = Cε*ε := by change (c*ε)*D=(c*D)*ε; ring
    rw [H]
    exact hSmallε
  obtain ⟨_hΓC,hΓI,V,hVsmooth,hVE,_hVComp,hVS,hVI,hV₂,hV0,hVBound,hVMatch⟩ :=
    selectV K hK hKE hKB hKt hVol f hf hComp hfSupp hF₀ hFr hFe
  have hLocal := hLocalBound K hK hKE hKB hKt hVol f hf hComp hfSupp hF₁ hF₀ hFr hFp hFe
    V hVE hVS hVI hV₂ hV0 hVMatch
  let v := fun (θ : S) (t : ℝ) => compareShapeVariation_manuscriptLiteralFourier
    (fun x => (V x : ℂ)) ((t/h K θ) • (θ : E))
  let Bv := fun θ : S => (b*κ)*∫ ξ : E, (v θ ‖ξ‖ * conj (P θ ‖ξ‖)).re ∂μ
  obtain ⟨hAK,_hAL,hBI,hSign⟩ := hPair K L hK hL hKE hLE hKB hKt hLB hLt
    q hq τ δ hτ hδ V hVsmooth.continuous hVE hVS hVI hV₂ hV0 hNorm
  obtain ⟨_hHC,hHB⟩ := manuscript_actual_comparison_support_bounds K hK hKB hKt
  obtain ⟨hωfin,hωM⟩ := manuscript_actual_comparison_sphere_weight_mass_bound d (h K)
    (fun θ => (hHB θ).1)
  let _ : IsFiniteMeasure (ω K) := ⟨hωfin⟩
  obtain ⟨hGapInt,hFields⟩ := manuscript_actual_normalized_comparison_spectral_fields
    r K hK hKE hKB hKt hVol q hq τ hτ f I hf (hf.integrable_of_hasCompactSupport hComp)
      hf₂ hfOrigin hF₁ hNorm
  have hN : Real.sqrt (∫ x, (V x)^2) ≤ CV * ∫ θ, Γ θ ∂ω K := hVBound
  have hG : |∫ θ, Bv θ ∂ω K| ≤ Cp*ε*Real.sqrt (∫ x, (V x)^2) := hSign
  have H := manuscript_comparison_actual_weighted_integration_from_fields
    (ω K) Q Bv Γ z W Gap b I (μ.real K) (∫ θ, A K θ ∂ω K) M Cp CV D ε
    (Real.sqrt (∫ x, (V x)^2)) hb hVol hI hωM hCp hε hN hG (hFields Bv Γ hBI hΓI)
      (hLocal q τ s hτ hs hSmallτ hsD hNorm)
  obtain ⟨hV0,hVb,hGap⟩ := H
  rw [hGapInt] at hGap
  exact ⟨hV0,hVb,hGap⟩

end TuranConvex
