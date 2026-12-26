module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Linarith

public section

/-! The existing finite contrast and square-charge theorems for arbitrary arrays. -/
namespace TwoTapes

open Finset
open scoped BigOperators

theorem prefix_contrast (k : ℕ) (d : ℕ → ℝ) (q : ℝ) :
    let w := fun j : ℕ => if j = 0 then -(k : ℝ) else 1
    (∑ j ∈ range (k+1), w j) = 0 ∧
    (∑ j ∈ range (k+1), (w j)^2) = (k+1 : ℝ) * k ∧
    (∑ j ∈ range (k+1), w j * (d j - q)) =
      (∑ j ∈ range (k+1), d j) - (k+1 : ℝ) * d 0 := by
  dsimp only
  constructor
  · rw [sum_range_succ']
    simp
  constructor
  · rw [sum_range_succ']
    simp
    ring
  · rw [sum_range_succ', sum_range_succ']
    simp only [Nat.succ_ne_zero, ite_false, one_mul, ite_true, sum_sub_distrib,
      sum_const, card_range, nsmul_eq_mul]
    ring

theorem actual_failure_charge (b k : ℕ) (m q : ℝ) (d : ℕ → ℝ) (hm : 0 < m)
    (hr : k+1 < b) (hfail : m^2 <
      ((∑ j ∈ range (k+1), d j) - (k+1 : ℝ) * d 0)^2) :
    (b : ℝ)^2 * m < (b : ℝ)^4 * ((∑ j ∈ range b, (d j - q)^2) / m) := by
  let w := fun j : ℕ => if j = 0 then -(k : ℝ) else 1
  have hw : (∑ j ∈ range (k+1), (w j)^2) = (k+1 : ℝ) * k :=
    (prefix_contrast k d q).2.1
  have hd : (∑ j ∈ range (k+1), w j * (d j - q)) =
      (∑ j ∈ range (k+1), d j) - (k+1 : ℝ) * d 0 :=
    (prefix_contrast k d q).2.2
  have hc := sum_mul_sq_le_sq_mul_sq (range (k+1)) w (fun j => d j - q)
  rw [hw, hd] at hc
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.zero_lt_of_lt hr
  have hr' : (k+1 : ℝ) ≤ b := by exact_mod_cast hr.le
  have hk' : (k : ℝ) ≤ b := by linarith
  have hmono : (∑ j ∈ range (k+1), (d j - q)^2) ≤
      ∑ j ∈ range b, (d j - q)^2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono hr.le) fun _ _ _ => sq_nonneg _
  have hh : m^2 < (b : ℝ)^2 * ∑ j ∈ range b, (d j - q)^2 := by
    apply hfail.trans_le (hc.trans _)
    rw [pow_two]
    exact mul_le_mul (mul_le_mul hr' hk' (Nat.cast_nonneg _) hb.le) hmono
      (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hb.le hb.le)
  have hz := mul_lt_mul_of_pos_left hh (sq_pos_of_pos hb)
  have he : (b : ℝ)^4 * ((∑ j ∈ range b, (d j - q)^2) / m) =
      ((b : ℝ)^4 * ∑ j ∈ range b, (d j - q)^2) / m := by ring
  rw [he]
  apply (lt_div_iff₀ hm).2
  nlinarith only [hz]

theorem head_failure_charge (b k heads : ℕ) (m : ℝ)
    (d : ℕ → Fin heads → ℝ) (hm : 0 < m) (hr : k+1 < b) (i : Fin heads)
    (hfail : m^2 < ((∑ j ∈ range (k+1), d j i) - (k+1 : ℝ) * d 0 i)^2) :
    (b : ℝ)^2 * m < (b : ℝ)^4 *
      ((∑ u : Fin heads, ∑ j ∈ range b,
        (d j u - (∑ v ∈ range b, d v u) / b)^2) / m) := by
  have h := actual_failure_charge b k m ((∑ v ∈ range b, d v i) / b)
    (fun j => d j i) hm hr hfail
  apply h.trans_le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ hm.le
  exact single_le_sum (f := fun u : Fin heads => ∑ j ∈ range b, (d j u - (∑ v ∈ range b, d v u) / b)^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)

end TwoTapes
