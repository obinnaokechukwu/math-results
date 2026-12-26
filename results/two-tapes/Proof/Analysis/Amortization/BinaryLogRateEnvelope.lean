module

public import Mathlib.Data.Nat.Log

@[expose] public section

namespace TwoTapes.Schedule

/-- Dominate each integer epoch rate by the final exponent's rate. -/
theorem binaryLogRateEnvelope (S j : ℕ) (h : j ≤ S) :
    j * Nat.log 2 S ≤ S * (Nat.log 2 j + 1) := by
  have powerComparison (u : ℕ) (hu : 1 ≤ u) : ∀ d : ℕ,
      2 ^ u * (u + d) ≤ 2 ^ (u + d) * u := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have oneLe : 1 ≤ u + d := hu.trans (Nat.le_add_right u d)
      have step : u + d + 1 ≤ (u + d) * 2 := by
        calc
          _ ≤ u + d + (u + d) := Nat.add_le_add_left oneLe (u + d)
          _ = _ := (Nat.mul_two (u + d)).symm
      calc
        2 ^ u * (u + d + 1) ≤ 2 ^ u * ((u + d) * 2) := Nat.mul_le_mul_left _ step
        _ = (2 ^ u * (u + d)) * 2 := (Nat.mul_assoc _ _ _).symm
        _ ≤ (2 ^ (u + d) * u) * 2 := Nat.mul_le_mul_right _ ih
        _ = 2 ^ (u + d + 1) * u := by
          rw [Nat.pow_add_one 2 (u + d)]
          exact Nat.mul_right_comm _ _ _
  by_cases hS : S = 0
  · subst S
    simp
  · let t := Nat.log 2 S
    let l := Nat.log 2 j
    change j * t ≤ S * (l + 1)
    have hlogs : l ≤ t := Nat.log_mono_right h
    by_cases heq : l = t
    · have hGrow : t ≤ l + 1 := by
        rw [← heq]
        exact Nat.le_succ l
      exact (Nat.mul_le_mul_right t h).trans (Nat.mul_le_mul_left S hGrow)
    · let u := l + 1
      have hU : 1 ≤ u := Nat.succ_le_succ (Nat.zero_le l)
      have hUT : u ≤ t := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hlogs heq)
      have hjPow : j ≤ 2 ^ u :=
        Nat.le_of_lt (Nat.lt_pow_succ_log_self (Nat.lt_succ_self 1) j)
      have powCross : 2 ^ u * t ≤ 2 ^ t * u := by
        have hp := powerComparison u hU (t - u)
        rwa [Nat.add_sub_of_le hUT] at hp
      calc
        j * t ≤ 2 ^ u * t := Nat.mul_le_mul_right t hjPow
        _ ≤ 2 ^ t * u := powCross
        _ ≤ S * u := Nat.mul_le_mul_right u (Nat.pow_log_le_self 2 hS)

end TwoTapes.Schedule
