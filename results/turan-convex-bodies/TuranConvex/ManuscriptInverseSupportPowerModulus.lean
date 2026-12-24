module
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace TuranConvex

/-- Exact fixed inverse-power modulus on the literal support-function
range. The manuscript uses exponent D+2j after combining the measure
density h^(-D) and the order-2j derivative scaling. -/
public theorem manuscript_inverse_support_power_difference_le (k : ℕ) (a b : ℝ)
    (ha : (1/2 : ℝ) ≤ a) (hb : (1/2 : ℝ) ≤ b) :
    |(a^k)⁻¹ - (b^k)⁻¹| ≤ ((4 : ℝ) * (k : ℝ) * 2^(k-1)) * |a-b| := by
  have ap : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have bp : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have ab : (1/4 : ℝ) ≤ a*b := by
    have H := mul_le_mul ha hb (by norm_num : (0 : ℝ) ≤ 1/2) ap.le
    simpa only [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] using H
  have hInv : a⁻¹ - b⁻¹ = (b-a)/(a*b) := by
    field_simp [ap.ne',bp.ne']
  have hdist : |a⁻¹-b⁻¹| ≤ 4*|a-b| := by
    rw [hInv, abs_div, abs_of_pos (mul_pos ap bp), abs_sub_comm b a]
    apply (div_le_iff₀ (mul_pos ap bp)).mpr
    calc
      |a-b| = (4*|a-b|)*(1/4) := by ring
      _ ≤ (4*|a-b|)*(a*b) :=
        mul_le_mul_of_nonneg_left ab (mul_nonneg (by norm_num) (abs_nonneg _))
  have ai : |a⁻¹| ≤ 2 := by
    rw [abs_of_nonneg (inv_nonneg.mpr ap.le), ← one_div]
    exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/2) ha).trans_eq (by norm_num)
  have bi : |b⁻¹| ≤ 2 := by
    rw [abs_of_nonneg (inv_nonneg.mpr bp.le), ← one_div]
    exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/2) hb).trans_eq (by norm_num)
  rw [← inv_pow, ← inv_pow]
  calc
    _ ≤ |a⁻¹-b⁻¹| * (k : ℝ) * max |a⁻¹| |b⁻¹|^(k-1) :=
      abs_pow_sub_pow_le a⁻¹ b⁻¹ k
    _ ≤ (4*|a-b|) * (k : ℝ) * 2^(k-1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hdist (Nat.cast_nonneg _))
        (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) (max_le ai bi) _)
        (pow_nonneg ((abs_nonneg _).trans (le_max_left _ _)) _)
        (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (Nat.cast_nonneg _))
    _ = _ := by ring

end TuranConvex
