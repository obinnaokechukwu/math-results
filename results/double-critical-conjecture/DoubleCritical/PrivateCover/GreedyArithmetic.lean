module

public import Mathlib.Data.Nat.Basic

/-! Exact integer version of Lemma 3.1's greedy bound:
2^(6j+3)·(7/8)^(48j) < 1 for j≥3. No floating error. -/

@[expose] public section
namespace DoubleCritical.PrivateCover

theorem greedy_six_step_contraction : 2*7^6 < (8:ℕ)^6 := by decide

theorem greedy_bound (j : ℕ) (hj : 3≤j) :
    2^(6*j+3)*7^(48*j) < (8:ℕ)^(48*j) := by
  have hpow := Nat.pow_le_pow_left (Nat.le_of_lt greedy_six_step_contraction) (8*j)
  simp only [Nat.mul_pow,←Nat.pow_mul] at hpow
  rw [show 6*(8*j)=48*j by omega] at hpow
  have hs : 2^(6*j+3) < (2:ℕ)^(8*j) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos (by decide : 0 < (7:ℕ)))) hpow

/-- Exact terminal arithmetic for the incidence-greedy recurrence.
Residual is an integer count, so a strict positive upper bound below one
forces zero. The actual recurrence is a separate counting proof. -/
theorem greedy_residual_zero (j r : ℕ) (hj : 3≤j)
    (h : r*8^(48*j) ≤ 2^(6*j+3)*7^(48*j)) : r=0 := by
  by_contra hr
  have hr1 : 1≤r := by omega
  have hb := greedy_bound j hj
  have hle := Nat.mul_le_mul_right (8^(48*j)) hr1
  rw [Nat.one_mul] at hle
  exact (Nat.not_lt_of_ge (Nat.le_trans hle h)) hb

end DoubleCritical.PrivateCover
