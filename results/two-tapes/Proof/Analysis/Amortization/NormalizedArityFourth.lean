module

public import TwoTapes.Schedule

@[expose] public section

namespace TwoTapes.Schedule

/-- The fourth-power arity factor in the natural logarithmic normalization. -/
theorem normalizedArityFourth :
    ∀ (S s : ℕ), 2 ^ 25 ≤ S → s ≤ S →
      (Nat.log 2 S + 1) * (TwoTapes.Schedule.arity s) ^ 4 ≤ 256 * S := by
  intro S s hS hs
  let t := Nat.log 2 S
  let q := t / 5
  have ht : 25 ≤ t := Nat.le_log_of_pow_le (by decide) hS
  have hq : 5 ≤ q := by
    dsimp only [q]
    omega
  have growth : ∀ a : ℕ, 5 * (5 + a) + 5 ≤ 2 ^ (5 + a) := by
    intro a
    induction a with
    | zero => decide
    | succ a ih =>
      calc
        5 * (5 + (a + 1)) + 5 ≤ (5 * (5 + a) + 5) * 2 := by omega
        _ ≤ 2 ^ (5 + a) * 2 := Nat.mul_le_mul_right 2 ih
        _ = 2 ^ (5 + (a + 1)) := (Nat.pow_add_one 2 (5 + a)).symm
  have atQ : 5 * q + 5 ≤ 2 ^ q := by
    have splitQ : 5 + (q - 5) = q := by omega
    simpa only [splitQ] using growth (q - 5)
  have logFactor : t + 1 ≤ 2 ^ q := by
    have h : t + 1 ≤ 5 * q + 5 := by
      dsimp only [q]
      omega
    exact h.trans atQ
  have hFive : 5 * q ≤ t := by
    dsimp only [q]
    omega
  have logMono : Nat.log 2 s ≤ t := Nat.log_mono_right hs
  have decrementCap : decrement s ≤ 2 + q := by
    unfold decrement
    exact (Nat.min_le_right _ _).trans (by
      dsimp only [q]
      omega)
  have arityCap : (arity s) ^ 4 ≤ 2 ^ (8 + 4 * q) := by
    calc
      (arity s) ^ 4 = 2 ^ (decrement s * 4) := (Nat.pow_mul 2 (decrement s) 4).symm
      _ ≤ 2 ^ (8 + 4 * q) := Nat.pow_le_pow_right (by decide) (by omega)
  change (t + 1) * (arity s) ^ 4 ≤ 256 * S
  calc
    _ ≤ 2 ^ q * 2 ^ (8 + 4 * q) := Nat.mul_le_mul logFactor arityCap
    _ = 2 ^ (q + (8 + 4 * q)) := (Nat.pow_add 2 q (8 + 4 * q)).symm
    _ = 2 ^ (8 + 5 * q) := congrArg (fun e : ℕ => (2 : ℕ) ^ e) (by omega)
    _ = 256 * 2 ^ (5 * q) := Nat.pow_add 2 8 (5 * q)
    _ ≤ 256 * 2 ^ t := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_right (by decide) hFive)
    _ ≤ 256 * S := Nat.mul_le_mul_left 256 (Nat.pow_log_le_self 2 (by omega : S ≠ 0))

end TwoTapes.Schedule
