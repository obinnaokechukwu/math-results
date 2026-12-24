module
public import TuranConvex.QuantitativeSpectrum
public import TuranConvex.FixedGeometry
public import TuranConvex.LocalCriterion
import all TuranConvex.QuantitativeSpectrum
import all TuranConvex.Interface
import all TuranConvex.BodyAutocorrelation
import all TuranConvex.RealCorrection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section
open MeasureTheory
open scoped ComplexOrder Pointwise

namespace TuranConvex

/-- Exact rational margin for the manuscript's actual window, shift and volume. -/
theorem planarLower_numeric_margin :
    let h := planarLowerH
    let δ := planarLowerDelta
    let τ : ℝ := (planarLowerLambda^4)⁻¹
    let V : ℝ := 29 / 24
    let D : ℝ := (1 / (3 * h))^2 * (16/225 - δ * (1 + 3 * 2 / (4 * h^2)))
    0 < h ∧ 0 < δ ∧ 0 < τ ∧
      δ * (1 + 3 * 2 / (4 * h^2)) < 16/225 ∧
      D = 40832380928/6328125 ∧ 6400 < D ∧
      0 < V - τ * D ∧ (1 + 5 / 10^45) * V < V^2 / (V - τ * D) := by
  norm_num [planarLowerH,planarLowerDelta,planarLowerLambda]

/-- The literal planar body's actual Turán ratio exceeds the exact lower certificate. -/
theorem planarStar_explicit_lower_ratio :
    1 + 5 / 10^45 <
      turanConstant ((2 : ℝ) • planarStarBody) / (volume planarStarBody).toReal := by
  let S := planarStarBody
  let U := (2:ℝ) • S
  let V : ℝ := 29/24
  let h := planarLowerH
  let δ := planarLowerDelta
  let L := planarLowerLambda
  let τ := (L^4)⁻¹
  let ω := planarPoint 0 L
  let D := (1/(3*h))^2*(16/225-δ*(1+3*2/(4*h^2)))
  obtain ⟨hh,_,hτ,hdq,hDex,hD6400,hden,hgain⟩ := planarLower_numeric_margin
  change 0 < V-τ*D at hden
  change (1+5/10^45)*V < V^2/(V-τ*D) at hgain
  have hD : 0 < D := lt_trans (by norm_num : (0:ℝ)<6400) hD6400
  have hV : 0 < V := by norm_num [V]
  obtain ⟨K,hK⟩ := planarStarBody_symmetricBody
  have hv : (volume S).toReal = V := planarStarBody_volume_real
  obtain ⟨q,hq,hclear₀,hrep⟩ := planarStar_fixed_minorant_clearance
  have hclear : PlanarCorrectionClearance (interior U) q h := by
    have heq : h = 1/1024 := by norm_num [h,planarLowerH]
    rw [heq]; exact hclear₀
  let g := planarShiftedCorrection h δ ω q
  let A := bodyAutocorrelation S
  obtain ⟨hAc,hAi,hAs⟩ := bodyAutocorrelation_regular K
  obtain ⟨_,hA0,hAm,hAF⟩ := bodyAutocorrelation_identities K
  rw [hK] at hAc hAi hAs hA0 hAm hAF
  rw [planarStarBody_volume_real] at hA0 hAm
  have hAhat (ξ : Ambient 2) : angularFourier A ξ = ((‖angularFourier (bodyIndicator S) ξ‖^2 : ℝ) : ℂ) := hAF ξ
  have hbodyReal : (fun x ↦ star (bodyIndicator S x)) = bodyIndicator S := by
    classical
    funext x; by_cases hx : x ∈ S <;> simp [bodyIndicator,hx]
  have hAsym (ξ : Ambient 2) : angularFourier A ξ = star (angularFourier A (-ξ)) := by
    have H := angularFourier_star (bodyIndicator S) ξ
    rw [hbodyReal] at H
    rw [hAhat ξ,hAhat (-ξ),H]; simp
  have hF (s t : ℝ) : angularFourier (bodyIndicator S) (planarPoint s t) = planarStarFourier s t := by
    unfold angularFourier planarStarFourier
    congr 1; funext x; by_cases hx : x ∈ S <;> simp [S] at hx <;> simp [bodyIndicator,S,hx]
  have hG (s t : ℝ) : angularFourier g (planarPoint s t) = ((planarLowerSpectrumCorrection s t : ℝ) : ℂ) := by
    have hs : (planarPoint s t - ω) 0 = s := by simp [ω,planarPoint]
    have ht : (planarPoint s t - ω) 1 = t-L := by rfl
    have hnorm : ‖planarPoint s t-ω‖^2 = planarLowerRadiusSq s t := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ)]
      simp only [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,hs,ht]
      rfl
    have hqe : (planarLowerMinorant s t : ℂ) = planarCorrectionMinorant q (planarPoint s t) := hrep _
    rw [show angularFourier g (planarPoint s t) = _ from planarShiftedCorrection_angularFourier h δ hh ω q (planarPoint s t)]
    unfold planarShiftedCorrectionSpectrum
    dsimp only
    rw [hs,ht,hnorm,←hqe,←Complex.ofReal_sub,←Complex.ofReal_mul]
    rfl
  have hpos (ξ : Ambient 2) : (0 : ℂ) ≤ angularFourier A ξ + (τ:ℂ)*angularFourier g ξ := by
    have hx : ξ = planarPoint (ξ 0) (ξ 1) := by ext i; fin_cases i <;> rfl
    let s := ξ 0; let t := ξ 1
    change ξ = planarPoint s t at hx
    rw [hx,hAhat,hF,hG,←Complex.ofReal_mul,←Complex.ofReal_add]
    apply Complex.zero_le_real.mpr
    have H := planarLower_corrected_spectrum_nonneg s t
    have hL : 0 ≤ L := by norm_num [L,planarLowerLambda]
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hL] at H
    have hτL : τ*(L^2)^2 = 1 := by dsimp [τ,L]; norm_num [planarLowerLambda]
    have H' := mul_nonneg hτ.le H
    change 0 ≤ τ*((L^2*‖planarStarFourier s t‖)^2+planarLowerSpectrumCorrection s t) at H'
    calc
      0 ≤ _ := H'
      _ = _ := by linear_combination (‖planarStarFourier s t‖^2)*hτL
  have hgm : 0 ≤ (∫ x, g x).re := by
    have H := planarLower_correction_nonneg_outside 0 0 (by norm_num [planarLowerRadiusSq,planarLowerR,planarLowerLambda])
    have hz : planarPoint 0 0 = 0 := by ext i; fin_cases i <;> rfl
    have hgf := hG 0 0
    rw [hz] at hgf
    have hc : (0 : ℂ) ≤ angularFourier g 0 := by rw [hgf]; exact Complex.zero_le_real.mpr H
    exact (Complex.nonneg_iff.mp (by simpa [angularFourier] using hc)).1
  have hgs : tsupport g ⊆ U := (planarShiftedCorrection_tsupport_subset (interior U) h δ hh ω q hclear).trans interior_subset
  obtain ⟨hgc,hgi⟩ := planarShiftedCorrection_continuous_integrable h δ hh ω q
  have hqreal : q 0 = ((q 0).re : ℂ) := by rw [hq]; simp
  have hδq : δ*(1+3*2/(4*h^2)) < (q 0).re := by rw [hq,Complex.ofReal_re]; exact hdq
  have hg0 : g 0 = -(D : ℂ) := by
    have H := (planarShiftedCorrection_at_zero (interior U) h δ hh ω q hclear hqreal hδq).2
    rw [(splineWindowPlane_properties h hh).2.2.2.2.1,hq,Complex.ofReal_re] at H
    exact H
  have hcorrected := correctedRealTest_angularFourier_nonneg A g hAi hgi τ hAsym hpos
  let f := correctedRealTest A g τ
  obtain ⟨hadm,_⟩ := normalizedCorrectedRealTest_admissible_strict U A g τ V D
    hAc hgc hAi hgi hAs hgs hA0 hg0 hAm hgm hτ hD hden hcorrected
  obtain ⟨_,_,_,hf0,hfm⟩ := correctedRealTest_properties U A g τ V D hAc hgc hAi hgi hAs hgs hA0 hg0 hAm
  have hnormalized : (∫ x, f x / f 0).re = (V^2+τ*(∫ x, g x).re)/(V-τ*D) := by
    change f 0 = _ at hf0
    change (∫ x, f x).re = _ at hfm
    rw [integral_div,hf0]
    simp only [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hfm]
  have hstrict : (1+5/10^45)*V < (∫ x, f x / f 0).re := by
    rw [hnormalized]; apply hgain.trans_le
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hτ.le hgm)) hden.le
  have hU : IsCompact U := by rw [show U = (2:ℝ) • (K.1 : Set (Ambient 2)) by rw [hK]]; exact K.1.isCompact.smul _
  have HT := lt_turanConstant_of_admissible_objective U _ _ hadm (objectiveValues_bddAbove_isCompact hU) hstrict
  rw [show (volume planarStarBody).toReal = V from hv,lt_div_iff₀ hV]; exact HT

end TuranConvex
