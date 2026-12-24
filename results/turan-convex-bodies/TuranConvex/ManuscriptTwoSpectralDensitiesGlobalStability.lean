module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.ManuscriptUnitRealSquareL1CosineBound
import TuranConvex.ManuscriptLpTwoFromNormSquare
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory

namespace TuranConvex

public theorem manuscript_two_spectral_densities_global_stability
    {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (F G Ω : E → ℝ) (κ m V I : ℝ)
    (hκ : 0 < κ) (hm : 0 ≤ m) (hV : 0 < V) (hI : V ≤ I)
    (hF : Integrable F μ) (hG : Integrable G μ)
    (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hFM : κ * (∫ x, F x ∂μ) = 1) (hGM : κ * (∫ x, G x ∂μ) = 1)
    (hΩ : MemLp Ω 2 μ) (hΩM : κ * (∫ x, (Ω x)^2 ∂μ) = m)
    (hFO : Real.sqrt I * m ≤ κ * ∫ x, Real.sqrt (F x) * Ω x ∂μ)
    (hGO : Real.sqrt V * m ≤ κ * ∫ x, Real.sqrt (G x) * Ω x ∂μ) :
    κ * (∫ x, |F x - G x| ∂μ) ≤ 4 * Real.sqrt (1 - V*m) := by
  have hFI : Integrable (fun x => κ*F x) μ := hF.const_mul κ
  have hGI : Integrable (fun x => κ*G x) μ := hG.const_mul κ
  have hGapI : Integrable (fun x => |F x-G x|) μ := (hF.sub hG).abs
  by_cases hm0 : m = 0
  · have hLe : (∫ x, |F x-G x| ∂μ) ≤ ∫ x, F x+G x ∂μ := by
      apply integral_mono hGapI (hF.add hG)
      intro x
      change |F x + -G x| ≤ F x + G x
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg,abs_of_nonneg (hF0 x),abs_of_nonneg (hG0 x)])
    have H := mul_le_mul_of_nonneg_left hLe hκ.le
    have hAdd : (∫ x, F x+G x ∂μ) = (∫ x,F x ∂μ) + ∫ x,G x ∂μ := integral_add hF hG
    rw [hAdd,mul_add,hFM,hGM] at H
    simpa only [hm0,mul_zero,sub_zero,Real.sqrt_one,mul_one] using H.trans (by norm_num : (1+1 : ℝ) ≤ 4)
  have hmP : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
  let u := fun x => Real.sqrt κ * Real.sqrt (F x)
  let v := fun x => Real.sqrt κ * Real.sqrt (G x)
  let w := fun x => (Real.sqrt κ / Real.sqrt m) * Ω x
  have huSq (x : E) : (u x)^2 = κ*F x := by
    change (Real.sqrt κ * Real.sqrt (F x))^2 = _
    rw [mul_pow,Real.sq_sqrt hκ.le,Real.sq_sqrt (hF0 x)]
  have hvSq (x : E) : (v x)^2 = κ*G x := by
    change (Real.sqrt κ * Real.sqrt (G x))^2 = _
    rw [mul_pow,Real.sq_sqrt hκ.le,Real.sq_sqrt (hG0 x)]
  have hu1 : (∫ x, (u x)^2 ∂μ) = 1 := by simp_rw [huSq]; rwa [integral_const_mul]
  have hv1 : (∫ x, (v x)^2 ∂μ) = 1 := by simp_rw [hvSq]; rwa [integral_const_mul]
  have hu : MemLp u 2 μ := by
    refine manuscript_memLp_two_of_integrable_norm_sq _ ((Real.continuous_sqrt.comp_aestronglyMeasurable hF.aestronglyMeasurable).const_mul _ ) ?_
    refine hFI.congr (ae_of_all μ fun x => ?_)
    change κ*F x = ‖u x‖^2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),huSq]
  have hv : MemLp v 2 μ := by
    refine manuscript_memLp_two_of_integrable_norm_sq _ ((Real.continuous_sqrt.comp_aestronglyMeasurable hG.aestronglyMeasurable).const_mul _ ) ?_
    refine hGI.congr (ae_of_all μ fun x => ?_)
    change κ*G x = ‖v x‖^2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),hvSq]
  have hw : MemLp w 2 μ := by
    have he : ((Real.sqrt κ / Real.sqrt m) : ℝ) • Ω = w := by
      funext x
      rfl
    rw [← he]
    exact hΩ.const_smul (Real.sqrt κ / Real.sqrt m)
  have hwSq (x : E) : (w x)^2 = (κ/m)*(Ω x)^2 := by
    change ((Real.sqrt κ / Real.sqrt m)*Ω x)^2 = _
    rw [mul_pow,div_pow,Real.sq_sqrt hκ.le,Real.sq_sqrt hm]
  have hw1 : (∫ x, (w x)^2 ∂μ) = 1 := by
    simp_rw [hwSq]
    rw [integral_const_mul]
    calc
      _ = (κ * ∫ x, (Ω x)^2 ∂μ) / m := by ring
      _ = 1 := by rw [hΩM, div_self hm0]
  have hPair (A : E → ℝ) :
      (∫ x, (Real.sqrt κ * A x) * w x ∂μ) =
        (κ * ∫ x, A x * Ω x ∂μ) / Real.sqrt m := by
    have he (x : E) : (Real.sqrt κ*A x)*w x = (κ/Real.sqrt m)*(A x*Ω x) := by
      change (Real.sqrt κ*A x)*((Real.sqrt κ / Real.sqrt m)*Ω x) = _
      calc
        _ = ((Real.sqrt κ)^2 / Real.sqrt m)*(A x*Ω x) := by ring
        _ = _ := by rw [Real.sq_sqrt hκ.le]
    simp_rw [he]
    rw [integral_const_mul]
    ring
  have hLo (a : ℝ) (ha : V ≤ a) (J : ℝ)
      (hJ : Real.sqrt a*m ≤ J) : Real.sqrt (V*m) ≤ J / Real.sqrt m := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 hmP)).2
    rw [Real.sqrt_mul hV.le, mul_assoc, ← pow_two, Real.sq_sqrt hm]
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ha) hm).trans hJ
  have huLo : Real.sqrt (V*m) ≤ ∫ x, u x*w x ∂μ := by
    change Real.sqrt (V*m) ≤ ∫ x, (Real.sqrt κ*Real.sqrt (F x))*w x ∂μ
    rw [hPair]
    exact hLo I hI _ hFO
  have hvLo : Real.sqrt (V*m) ≤ ∫ x, v x*w x ∂μ := by
    change Real.sqrt (V*m) ≤ ∫ x, (Real.sqrt κ*Real.sqrt (G x))*w x ∂μ
    rw [hPair]
    exact hLo V le_rfl _ hGO
  have hSqrt (J : ℝ) (hj : Real.sqrt (V*m) ≤ J) :
      Real.sqrt (1-J^2) ≤ Real.sqrt (1-V*m) := by
    apply Real.sqrt_le_sqrt
    have hss := mul_le_mul hj hj (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hj)
    rw [← pow_two,Real.sq_sqrt (mul_nonneg hV.le hm),← pow_two] at hss
    exact sub_le_sub_left hss _
  have hUW := (manuscript_unit_real_square_l1_cosine_bound μ u w hu hw hu1 hw1).trans
    (mul_le_mul_of_nonneg_left (hSqrt _ huLo) (by norm_num))
  have hVW := (manuscript_unit_real_square_l1_cosine_bound μ v w hv hw hv1 hw1).trans
    (mul_le_mul_of_nonneg_left (hSqrt _ hvLo) (by norm_num))
  have hwi : Integrable (fun x => (w x)^2) μ := by
    have eW : (fun x => (w x)^2) = w*w := by
      funext x
      change w x ^ 2 = w x*w x
      exact pow_two _
    rw [eW]
    exact hw.integrable_mul hw
  have hUi : Integrable (fun x => (u x)^2) μ := by simpa only [huSq] using hFI
  have hVi : Integrable (fun x => (v x)^2) μ := by simpa only [hvSq] using hGI
  have hT : (∫ x, |(u x)^2-(v x)^2| ∂μ) ≤
      ∫ x, |(u x)^2-(w x)^2| + |(v x)^2-(w x)^2| ∂μ := by
    apply integral_mono ((hUi.sub hVi).abs) ((hUi.sub hwi).abs.add (hVi.sub hwi).abs)
    intro x
    change |(u x)^2-(v x)^2| ≤ |(u x)^2-(w x)^2| + |(v x)^2-(w x)^2|
    calc
      _ = |((u x)^2-(w x)^2) + ((w x)^2-(v x)^2)| := congrArg abs (by ring)
      _ ≤ _ := (abs_add_le _ _).trans_eq (by rw [abs_sub_comm ((w x)^2) ((v x)^2)])
  have hAdd : (∫ x, |(u x)^2-(w x)^2|+|(v x)^2-(w x)^2| ∂μ) =
      (∫ x, |(u x)^2-(w x)^2| ∂μ) + ∫ x, |(v x)^2-(w x)^2| ∂μ :=
    integral_add (hUi.sub hwi).abs (hVi.sub hwi).abs
  rw [hAdd] at hT
  have hMain := hT.trans (add_le_add hUW hVW)
  have hEq (x : E) : |(u x)^2-(v x)^2| = κ*|F x-G x| := by
    rw [huSq,hvSq,← mul_sub,abs_mul,abs_of_nonneg hκ.le]
  simp_rw [hEq] at hMain
  rw [integral_const_mul] at hMain
  linarith only [hMain]

end TuranConvex
