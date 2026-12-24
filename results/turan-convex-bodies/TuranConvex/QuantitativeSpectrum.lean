module
public import TuranConvex.ConcreteStar
import all TuranConvex.ConcreteStar
import all TuranConvex.Interface
import all TuranConvex.FiniteMinorant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open scoped RealInnerProductSpace
namespace TuranConvex

private theorem planarLower_inner (p q s t : ℝ) :
    inner ℝ (planarPoint p q) (planarPoint s t) = p*s+q*t := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, planarPoint]; ring

private theorem planarLower_model_eq (s t : ℝ) :
    determinantModel planarStarFrequencies planarStarAmplitudes (fun _ ↦ 0)
      (planarPoint s t) = planarCosineModel s t := by
  simp [determinantModel, determinantPhase, planarStarAmplitudes, planarStarFrequencies,
    Fin.sum_univ_four, planarLower_inner, planarCosineModel]
  congr 2 <;> ring_nf

private theorem planarLower_window_bounds (s t : ℝ) :
    0 ≤ planarLowerWindow s t ∧ planarLowerWindow s t ≤ 1 := by
  have hh (x : ℝ) : Real.sinc x ^ 4 ≤ 1 := by
    simpa [(show Even (4 : ℕ) by decide).pow_abs] using
      pow_le_pow_left₀ (abs_nonneg (Real.sinc x)) (Real.abs_sinc_le_one x) 4
  constructor
  · unfold planarLowerWindow
    positivity
  · unfold planarLowerWindow
    exact (mul_le_mul (hh _) (hh _) (by positivity) zero_le_one).trans_eq (one_mul 1)

private theorem planarLower_radius_nonneg (s t : ℝ) : 0 ≤ planarLowerRadiusSq s t := by
  unfold planarLowerRadiusSq
  positivity

private theorem planarLower_scalar_ratio (t : ℝ)
    (hvR : |t - planarLowerLambda| ≤ planarLowerR) :
    0 < t ∧ 1 / t ≤ 2 / planarLowerLambda ∧
      (planarLowerLambda / t)^2 ≤ 2 ∧
      |(planarLowerLambda / t)^2 - 1| ≤ 4 * |t - planarLowerLambda| / planarLowerLambda := by
  let L := planarLowerLambda
  have hL : 0 < L := by norm_num [L, planarLowerLambda]
  have hlo : (9/10 : ℝ) * L ≤ t := by
    have h := (abs_le.mp hvR).1
    change -planarLowerR ≤ t - L at h
    have hh : planarLowerR ≤ L / 10 := by norm_num [planarLowerR, L, planarLowerLambda]
    linarith
  have hhi : t ≤ (11/10 : ℝ) * L := by
    have h := (abs_le.mp hvR).2
    change t - L ≤ planarLowerR at h
    have hh : planarLowerR ≤ L / 10 := by norm_num [planarLowerR, L, planarLowerLambda]
    linarith
  have ht : 0 < t := by linarith
  have htsq := sq_pos_of_pos ht
  have hlowSq := pow_le_pow_left₀ (show 0 ≤ (9/10 : ℝ) * L by positivity) hlo 2
  refine ⟨ht, (div_le_div_iff₀ ht hL).mpr (by linarith), ?_, ?_⟩
  · change (L / t)^2 ≤ 2
    rw [div_pow, div_le_iff₀ htsq]
    nlinarith
  · change |(L / t)^2 - 1| ≤ 4 * |t - L| / L
    have he : (L / t)^2 - 1 = -(t - L) * (t + L) / t^2 := by
      field_simp [ht.ne']
      ring
    have hquot : (t + L) / t^2 ≤ 4 / L := by
      apply (div_le_div_iff₀ htsq hL).mpr
      have hh := mul_le_mul_of_nonneg_right hhi hL.le
      nlinarith
    rw [he, abs_div, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ t + L),
      abs_of_nonneg htsq.le]
    calc
      _ = |t - L| * ((t + L) / t^2) := by ring
      _ ≤ |t - L| * (4 / L) := mul_le_mul_of_nonneg_left hquot (abs_nonneg _)
      _ = _ := by ring

/-- Exact coefficient and determinant bounds for the actual planar numerical witness. -/
theorem planarLower_model_minorant_bounds (s t : ℝ) :
    |planarCosineModel s t| ≤ 32 / 5 ∧
      |planarLowerMinorant s t| ≤ (32 / 5)^2 + 32 / 225 ∧
      planarLowerMinorant s t ≤ (planarCosineModel s t)^2 := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  obtain ⟨hp, hq⟩ := determinantModel_minorant_abs_le planarStarFrequencies
    planarStarAmplitudes (fun _ ↦ 0) 0 1 (planarPoint s t)
  have hs := determinantMinorant_le_model_sq planarStarFrequencies
    planarStarAmplitudes (fun _ ↦ 0) 0 1 h01 (planarPoint s t)
  rw [planarLower_model_eq] at hp hs
  constructor
  · norm_num [planarStarAmplitudes, Fin.sum_univ_four] at hp ⊢
    exact hp
  constructor
  · change |determinantMinorant planarStarFrequencies planarStarAmplitudes (fun _ ↦ 0)
      0 1 (planarPoint s t)| ≤ _
    norm_num [planarStarAmplitudes, Fin.sum_univ_four, min_def] at hq ⊢
    exact hq
  · exact hs

/-- The actual planar Fourier error meets the explicit numerical window bound. -/
theorem planarLower_scaledFourier_error (s t : ℝ)
    (hr : planarLowerRadiusSq s t ≤ planarLowerR^2) :
    ‖(planarLowerLambda : ℂ)^2 * planarStarFourier s t - (planarCosineModel s t : ℂ)‖ ≤
      320 * (1 + planarLowerRadiusSq s t) / planarLowerLambda := by
  let L := planarLowerLambda
  let v := t - L
  let P := planarCosineModel s t
  let T := planarStarFourier s t
  let C := (L / t)^2
  have hL : 0 < L := by norm_num [L, planarLowerLambda]
  have hvr : |v| ≤ planarLowerR := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num [planarLowerR])).mp
    rw [sq_abs]
    change s^2 + v^2 ≤ planarLowerR^2 at hr
    linarith [sq_nonneg s]
  obtain ⟨ht, htInv, hC, hCerr⟩ := planarLower_scalar_ratio t hvr
  change 1 / t ≤ 2 / L at htInv
  change C ≤ 2 at hC
  change |C - 1| ≤ 4 * |v| / L at hCerr
  have hCn : 0 ≤ C := sq_nonneg _
  have hModel : ‖(t : ℂ)^2 * T - (P : ℂ)‖ ≤ 2*(s^2+14*|s|+28)/t :=
    planarStarFourier_planarmodel s t ht
  have hP : |P| ≤ 7 := (planarLower_model_minorant_bounds s t).1.trans (by norm_num)
  have hpoly : s^2+14*|s|+28 ≤ 35*(1+s^2) := by
    nlinarith [sq_nonneg (|s|-1), sq_abs s, sq_nonneg s]
  have he : (L : ℂ)^2 * T - (P : ℂ) =
      (C : ℂ) * ((t : ℂ)^2 * T - (P : ℂ)) + ((C - 1 : ℝ) : ℂ) * (P : ℂ) := by
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    dsimp only [C]
    push_cast
    field_simp [htC]
    ring
  change ‖(L : ℂ)^2 * T - (P : ℂ)‖ ≤ 320 * (1 + (s^2+v^2)) / L
  rw [he]
  calc
    _ ≤ ‖(C : ℂ) * ((t : ℂ)^2 * T - (P : ℂ))‖ + ‖((C - 1 : ℝ) : ℂ) * (P : ℂ)‖ :=
      norm_add_le _ _
    _ = C * ‖(t : ℂ)^2 * T - (P : ℂ)‖ + |C - 1| * |P| := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hCn]
    _ ≤ 2 * (2*(s^2+14*|s|+28)/t) + (4*|v|/L)*7 := by
      gcongr
    _ ≤ 2 * (2*(35*(1+s^2))*(2/L)) + (4*|v|/L)*7 := by
      rw [div_eq_mul_one_div (2*(s^2+14*|s|+28)) t]
      gcongr
    _ = (280*(1+s^2)+28*|v|)/L := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hL.le
      nlinarith [sq_nonneg s, sq_nonneg (|v|-1), sq_abs v]

/-- The genuine scaled squared norm meets the exact δ-margin on the explicit R-ball. -/
theorem planarLower_squared_margin (s t : ℝ)
    (hr : planarLowerRadiusSq s t ≤ planarLowerR^2) :
    (planarCosineModel s t)^2 - planarLowerDelta * (1 + planarLowerRadiusSq s t) ≤
      ‖(planarLowerLambda : ℂ)^2 * planarStarFourier s t‖^2 := by
  let P := planarCosineModel s t
  let F := (planarLowerLambda : ℂ)^2 * planarStarFourier s t
  let r := planarLowerRadiusSq s t
  have hr0 : 0 ≤ r := planarLower_radius_nonneg s t
  have hP : |P| ≤ 7 := (planarLower_model_minorant_bounds s t).1.trans (by norm_num)
  have herr : ‖F - (P : ℂ)‖ ≤ 320*(1+r)/planarLowerLambda :=
    planarLower_scaledFourier_error s t hr
  have hdiff : |P| - ‖F‖ ≤ ‖F - (P : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] using
      norm_sub_norm_le (P : ℂ) F
  have hδ : 0 ≤ planarLowerDelta := by norm_num [planarLowerDelta]
  have hc : 14 * (320 * (1+r) / planarLowerLambda) ≤ planarLowerDelta * (1+r) := by
    have hk : (14*320 : ℝ) / planarLowerLambda ≤ planarLowerDelta := by
      norm_num [planarLowerLambda, planarLowerDelta]
    calc
      _ = (14*320 / planarLowerLambda)*(1+r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)
  change P^2 - planarLowerDelta*(1+r) ≤ ‖F‖^2
  by_cases hh : |P| ≤ ‖F‖
  · have hs := pow_le_pow_left₀ (abs_nonneg P) hh 2
    rw [sq_abs] at hs
    linarith [mul_nonneg hδ (show 0 ≤ 1+r by positivity)]
  · have ha : 0 ≤ |P| - ‖F‖ := sub_nonneg.mpr (le_of_not_ge hh)
    have hb : |P| + ‖F‖ ≤ 14 := by linarith [le_of_not_ge hh]
    have he := mul_le_mul (hdiff.trans herr) hb (show 0 ≤ |P| + ‖F‖ by positivity)
      (div_nonneg (by positivity) (show 0 ≤ planarLowerLambda by norm_num [planarLowerLambda]))
    nlinarith [he.trans (by simpa only [mul_comm] using hc), sq_abs P]

/-- The actual explicit correction is nonnegative outside the centered R-ball. -/
theorem planarLower_correction_nonneg_outside (s t : ℝ)
    (hr : planarLowerR^2 ≤ planarLowerRadiusSq s t) :
    0 ≤ planarLowerSpectrumCorrection s t := by
  have hb := (planarLower_model_minorant_bounds s t).2.1
  have hQ : planarLowerMinorant s t ≤ 42 :=
    (le_abs_self _).trans (hb.trans (by norm_num))
  have hδ : 0 ≤ planarLowerDelta := by norm_num [planarLowerDelta]
  have hdR : (42 : ℝ) ≤ planarLowerDelta * planarLowerR^2 := by
    norm_num [planarLowerDelta, planarLowerR]
  have hρ : planarLowerR^2 ≤ 1 + planarLowerRadiusSq s t := by linarith
  exact mul_nonneg (planarLower_window_bounds s t).1
    (sub_nonneg.mpr (hQ.trans (hdR.trans (mul_le_mul_of_nonneg_left hρ hδ))))

/-- Global sign of the actual unaveraged corrected scaled spectrum in the appendix. -/
theorem planarLower_corrected_spectrum_nonneg (s t : ℝ) :
    0 ≤ ‖(planarLowerLambda : ℂ)^2 * planarStarFourier s t‖^2 +
      planarLowerSpectrumCorrection s t := by
  by_cases hr : planarLowerRadiusSq s t ≤ planarLowerR^2
  · let W := planarLowerWindow s t
    let A := ‖(planarLowerLambda : ℂ)^2 * planarStarFourier s t‖^2
    let Q := planarLowerMinorant s t
    let B := planarLowerDelta * (1 + planarLowerRadiusSq s t)
    have hW := planarLower_window_bounds s t
    have hA : 0 ≤ A := sq_nonneg _
    have hAB : 0 ≤ A + B - Q := by
      have hP := (planarLower_model_minorant_bounds s t).2.2
      have hM := planarLower_squared_margin s t hr
      change Q ≤ _ at hP
      change _ - B ≤ A at hM
      linarith
    have h₁ : 0 ≤ (1-W)*A := mul_nonneg (sub_nonneg.mpr hW.2) hA
    have h₂ : 0 ≤ W*(A+B-Q) := mul_nonneg hW.1 hAB
    change 0 ≤ A + W*(B-Q)
    nlinarith
  · exact add_nonneg (sq_nonneg _) (planarLower_correction_nonneg_outside s t (le_of_not_ge hr))

end TuranConvex
