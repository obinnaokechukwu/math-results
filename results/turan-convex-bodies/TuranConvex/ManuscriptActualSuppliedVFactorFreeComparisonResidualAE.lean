module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
import TuranConvex.ManuscriptResidualSpectralPlateau
import TuranConvex.ManuscriptActualGoodLineOwnedLeftWitnessAE
import TuranConvex.ManuscriptActualGoodLineOwnedRightWitnessAE
import TuranConvex.ManuscriptOwnedLineFactorFreeComparison
import TuranConvex.ManuscriptActualComparisonSupportBounds
import TuranConvex.ManuscriptCenteredRadialLiteralProfileNorm
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open MeasureTheory Metric Set
open scoped ENNReal Pointwise ComplexConjugate BigOperators

namespace TuranConvex

public theorem manuscript_actual_supplied_V_factor_free_comparison_residual_ae
    (d r : ℕ) (e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let b := μ.real (closedBall (0 : E) 1)
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let φ := fun t : ℝ => ((b⁻¹ : ℝ) : ℂ) *
      compareShapeVariation_manuscriptLiteralFourier
        ((closedBall (0 : E) 1).indicator (fun _ : E => (1 : ℂ))) (t • (e₀ : E))
    ∃ C D : ℝ, 0 ≤ C ∧ 1 ≤ D ∧
      ∀ (K : Set E), IsCompact K → (∀ x ∈ K, -x ∈ K) →
        closedBall (0 : E) (1/2) ⊆ K → K ⊆ closedBall (0 : E) 2 → 0 < μ.real K →
      ∀ f : E → ℂ, Continuous f → HasCompactSupport f →
        Function.support f ⊆ (2 : ℝ) • K →
      let F := compareShapeVariation_manuscriptLiteralFourier f
      let Θ := compareShapeVariation_manuscriptLiteralFourier
        (K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ)))
      let h := fun θ : sphere (0 : E) 1 =>
        sSup ((fun y => inner ℝ (θ : E) y) '' K)
      let Z := fun ξ : E => (F ξ - (Θ ξ)^2)/(2*Θ ξ)
      let Γ := fun θ : sphere (0 : E) 1 =>
        (Finset.range (2*r+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos (2*r))⟩
          (fun n => ‖iteratedDeriv n (fun t : ℝ => Z ((t / h θ) • (θ : E))) 0‖)
      let omegaK := σ.withDensity (fun θ => (Real.toNNReal (((h θ)^(d+1))⁻¹) : ℝ≥0∞))
      Integrable F μ → F 0 = 1 → (∀ ξ, (F ξ).im = 0) → (∀ ξ, 0 ≤ (F ξ).re) → Function.Even F →
      ∀ V : E → ℝ, Function.Even V → tsupport V ⊆ ball 0 (1/2) →
        Integrable V → MemLp (fun x => (V x : ℂ)) 2 μ → (∫ x, V x) = 0 →
        let Vhat := compareShapeVariation_manuscriptLiteralFourier (fun x => (V x : ℂ))
        (∀ (θ : sphere (0 : E) 1) (n : ℕ), n ≤ 2*r →
          iteratedDeriv n (fun t : ℝ => Vhat ((t / h θ) • (θ : E))) 0 =
          iteratedDeriv n (fun t : ℝ => Z ((t / h θ) • (θ : E))) 0) →
        ∀ (q : sphere (0 : E) 1 → Fin (r+1) → ℝ) (τ s : ℝ),
          0 ≤ τ → 0 ≤ s → C*τ ≤ (1 : ℝ)/8 → s*D ≤ (1 : ℝ)/8 →
          let v := fun θ (t : ℝ) => Vhat ((t / h θ) • (θ : E))
          let ψ := fun θ (t : ℝ) => Θ ((t / h θ) • (θ : E))
          let P := fun θ (t : ℝ) => ((b⁻¹ : ℝ) : ℂ) *
            compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity (d+1) r (q θ))
              (t • (e₀ : E))
          let nDelta := fun θ => Real.sqrt ((b*κ) * ∫ ξ : E, ‖P θ ‖ξ‖-φ ‖ξ‖‖^2)
          let z := fun θ => Real.sqrt ((b*κ) * ∫ ξ : E, ((ψ θ ‖ξ‖).re - (P θ ‖ξ‖).re)^2)
          let Bv := fun θ => (b*κ) * ∫ ξ : E, (v θ ‖ξ‖ * conj (P θ ‖ξ‖)).re
          let Q := fun θ => (b*κ) * ∫ ξ : E, (F ((‖ξ‖ / h θ) • (θ : E))).re - ((ψ θ ‖ξ‖).re)^2
          let ℛ := fun θ => Q θ - (2*Bv θ + s*Γ θ) + 4*(z θ)^2 + (s*D)^2
          let Wψ := fun θ => (b*κ) * ∫ ξ : E, ((ψ θ ‖ξ‖).re)^2
          let Gap := fun θ => (b*κ) *
            ∫ ξ : E, |(F ((‖ξ‖ / h θ) • (θ : E))).re - ((ψ θ ‖ξ‖).re)^2|
          (∀ θ, nDelta θ ≤ τ) →
          ∀ᵐ θ ∂omegaK, 0 ≤ ℛ θ ∧
            Gap θ ≤ 4*Real.sqrt (Wψ θ)*Real.sqrt (ℛ θ) + 4*ℛ θ := by
  intro E μ b κ ν σ φ
  let Λ := (b*κ) * ((↑(d+1) : ℝ)*b)
  let J := ((↑(2*r+1) : ℝ)*2^(2*r) + 1)
  let χ := fun t => (manuscript_residual_spectral_plateau t : ℂ)
  let k : ℂ := ↑((2*Real.pi)⁻¹)
  let δ := 1 / (4 * (6 * ‖k‖ + 1))
  let KJet := ‖(2 : ℂ)⁻¹‖ * ((4+J)^(2*r) *
    ((‖k‖ * ∫ t : ℝ, ‖χ t‖) * ((2/δ^d)*(2/Λ))))
  obtain ⟨CC,hCC,hCentered⟩ := manuscript_centered_radial_coefficients_le_literal_profile_norm d r e₀
  have hb : 0 < b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
    ((isCompact_closedBall (0 : E) 1).measure_lt_top (μ := μ)).ne
  have hκ : 0 ≤ κ := inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _)
  have hΛ : 0 ≤ Λ := mul_nonneg (mul_nonneg hb.le hκ) (mul_nonneg (Nat.cast_nonneg _) hb.le)
  have hδ : 0 ≤ δ := by
    change 0 ≤ (1:ℝ) / (4 * (6 * ‖k‖ + 1))
    positivity
  have hJ : 0 ≤ J := by
    change 0 ≤ (↑(2*r+1) : ℝ)*2^(2*r) + 1
    positivity
  have hKJet : 0 ≤ KJet := by
    apply mul_nonneg (norm_nonneg _) (mul_nonneg ?_ ?_)
    · exact pow_nonneg (add_nonneg (by positivity) hJ) _
    · exact mul_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg (fun _ => norm_nonneg _)))
        (mul_nonneg (div_nonneg (by positivity) (pow_nonneg hδ _)) (div_nonneg (by positivity) hΛ))
  let C := 2*CC*KJet
  let D := 1+KJet
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg zero_le_two hCC.le) hKJet
  have hD : 1 ≤ D := le_add_of_nonneg_right hKJet
  refine ⟨C,D,hC,hD,?_⟩
  intro K hK hSym hLower hUpper hVol f hf hComp hSupp F Θ h Z Γ omegaK hF₁ hF₀ hFreal hFnonneg hFe
    V hVE hVSupp hVI hV₂ hV0 Vhat hVMatch
  obtain ⟨_hHC,hHB⟩ := manuscript_actual_comparison_support_bounds K hK hLower hUpper
  have hHpos (θ : sphere (0 : E) 1) : 0 < h θ := lt_of_lt_of_le (by norm_num) (hHB θ).1
  intro q τ s _hτ hs hSmallτ hSmalls v ψ P nDelta z Bv Q ℛ Wψ Gap hApprox
  have HL := manuscript_actual_good_line_owned_left_witness_ae
    K hK hSym hVol hHpos f hf hComp hSupp r hF₁ hF₀ hFreal hFnonneg hFe Vhat
      (fun θ n hn => hVMatch θ n hn)
  have HR := manuscript_actual_good_line_owned_right_witness_ae
    K hK hSym hLower hVol hHpos V hVE hVSupp hVI hV₂ hV0
  have habs : omegaK ≪ σ := MeasureTheory.withDensity_absolutelyContinuous σ _
  filter_upwards [HL.filter_mono habs.ae_le,HR.filter_mono habs.ae_le] with θ hLeft hRight
  obtain ⟨L⟩ := hLeft
  obtain ⟨T⟩ := hRight
  let A := fun t : ℝ => F ((t / h θ) • (θ : E))
  have hAE : Function.Even A := by
    intro t
    change F (((-t) / h θ) • (θ : E)) = F ((t / h θ) • (θ : E))
    rw [neg_div,neg_smul]
    exact hFe _
  have hDq : (∑ j : Fin (r+1), |(q θ j - if j = 0 then 1 else 0) /
      (∫ ω : sphere (0 : E) 1, (inner ℝ (e₀ : E) (ω : E))^(2*j.val) ∂σ)|) ≤ CC*τ :=
    ((hCentered (q θ)).2).trans (mul_le_mul_of_nonneg_left (hApprox θ) hCC.le)
  exact manuscript_owned_line_factor_free_comparison d r e₀ A (ψ θ) (v θ)
    (fun _ => hFreal _) hAE (q θ) KJet (Γ θ) CC τ s
      hKJet hs hSmallτ hSmalls hDq L T

end TuranConvex
