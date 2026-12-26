module

public import Init

@[expose] public section

namespace TwoTapes.TrailingInput

/-- All non-patch fields of the actual after-first advice. The two
distinct population profiles account for the 2+(D+1)*rows bound. -/
def originalFixedLateAdviceOverhead (_p κ c : Nat) : Nat := c + (1 + 2 * κ)

def originalLateNonpatchAdviceBudget (p κ c S D rows : Nat) : Nat :=
  originalFixedLateAdviceOverhead p κ c + (3 * p + 2) * (S + 2) +
    κ * (S + 2) * (2 + (D + 1) * rows)

def originalLateAdviceThreshold (p κ c den : Nat) : Nat :=
  4 * max 6 (25 * ((4 * den) * (originalFixedLateAdviceOverhead p κ c + (3 * p + 2) + 2 * κ)))

private theorem original_square_add_one_le_binary (k : Nat) :
    (k + 7) * (k + 7) ≤ 2 ^ (k + 6) := by
  induction k with
  | zero => decide
  | succ k ih =>
    let t := k + 7
    have hg : 3 * t ≤ t * t := Nat.mul_le_mul_right t (by dsimp [t]; omega)
    have hs : (t + 1) * (t + 1) ≤ 2 * (t * t) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    calc
      (k + 1 + 7) * (k + 1 + 7) = (t + 1) * (t + 1) := rfl
      _ ≤ 2 * (t * t) := hs
      _ ≤ 2 * 2 ^ (k + 6) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (k + 1 + 6) := by
        calc
          2 * 2 ^ (k + 6) = 2 ^ (k + 6) * 2 := Nat.mul_comm _ _
          _ = 2 ^ (k + 6 + 1) := (Nat.pow_succ 2 (k + 6)).symm
          _ = _ := rfl

private theorem original_one_add_le_pow_two (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- Explicit growth, with natural exponents and no continuity or
infinite probabilistic premise. The oversized cutoff is sufficient. -/
theorem trailing_original_scaled_quadratic_advice_le_leaf (C S leafExp : Nat)
    (large : 4 * max 6 (25 * C) ≤ S) (leafExponent : S / 2 ≤ leafExp) :
    C * ((S + 2) * (S + 2)) ≤ 2 ^ leafExp := by
  let t := S / 4
  have tEnough : max 6 (25 * C) ≤ t := by dsimp [t]; omega
  have tSix : 6 ≤ t := Nat.le_trans (Nat.le_max_left _ _) tEnough
  have enoughC : 25 * C ≤ 2 ^ t :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) tEnough)
      (Nat.le_trans (Nat.le_succ _) (original_one_add_le_pow_two t))
  have size : S + 2 ≤ 5 * (t + 1) := by
    dsimp [t]
    have rem := Nat.mod_lt S (show 0 < 4 by decide)
    have divide := Nat.div_add_mod' S 4
    omega
  have square : (t + 1) * (t + 1) ≤ 2 ^ t := by
    have eq : t - 6 + 6 = t := Nat.sub_add_cancel tSix
    have width : t - 6 + 7 = t + 1 := by omega
    simpa only [eq, width] using original_square_add_one_le_binary (t - 6)
  have exp : t + t ≤ leafExp := by
    have atHalf : t + t ≤ S / 2 := by dsimp [t]; omega
    exact Nat.le_trans atHalf leafExponent
  calc
    _ ≤ C * ((5 * (t + 1)) * (5 * (t + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul size size)
    _ = (25 * C) * ((t + 1) * (t + 1)) := by
      rw [show (25 : Nat) = 5 * 5 from rfl]
      ac_rfl
    _ ≤ (25 * C) * 2 ^ t := Nat.mul_le_mul_left _ square
    _ ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul_right _ enoughC
    _ = 2 ^ (t + t) := (Nat.pow_add 2 t t).symm
    _ ≤ 2 ^ leafExp := Nat.pow_le_pow_right (by decide) exp

/-- One public horizon threshold pays every genuine child width
m=rows*leaf, not just a chosen child or execution. This bound is stronger
than the 3m reserve used after the measured patch charge. -/
theorem trailing_original_late_nonpatch_uniform_reserve
    (p κ c den S D leafExp rows : Nat) (positiveRows : 0 < rows) (dyadicRoof : D ≤ 2 * S)
    (large : originalLateAdviceThreshold p κ c den ≤ S) (leafExponent : S / 2 ≤ leafExp) :
    (4 * den) * originalLateNonpatchAdviceBudget p κ c S D rows ≤ rows * 2 ^ leafExp := by
  let w := S + 2
  let fixed := originalFixedLateAdviceOverhead p κ c
  let scalars := 3 * p + 2
  let P := fixed + scalars + 2 * κ
  let C := (4 * den) * P
  have large' : 4 * max 6 (25 * C) ≤ S := large
  have leafPay := trailing_original_scaled_quadratic_advice_le_leaf C S leafExp large' leafExponent
  have wPos : 1 ≤ w := by dsimp [w]; omega
  have lin : w ≤ w * w := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left w wPos
  have wSq : 1 ≤ w * w := Nat.le_trans wPos lin
  have leafMetadata : fixed + scalars * w + κ * w * (D + 3) ≤ P * (w * w) := by
    have first : fixed ≤ fixed * (w * w) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left fixed wSq
    have second : scalars * w ≤ scalars * (w * w) := Nat.mul_le_mul_left _ lin
    have third : κ * w * (D + 3) ≤ 2 * κ * (w * w) := by
      have high : D + 3 ≤ 2 * w := by dsimp [w]; omega
      calc
        _ ≤ κ * w * (2 * w) := Nat.mul_le_mul_left _ high
        _ = _ := by ac_rfl
    calc
      _ ≤ fixed * (w * w) + scalars * (w * w) + 2 * κ * (w * w) :=
        Nat.add_le_add (Nat.add_le_add first second) third
      _ = P * (w * w) := by simp only [P, Nat.add_mul]
  have rowsOne : 1 ≤ rows := positiveRows
  have fields : 2 + (D + 1) * rows ≤ (D + 3) * rows := by
    have twice : 2 ≤ 2 * rows := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 rowsOne
    calc
      _ ≤ 2 * rows + (D + 1) * rows := Nat.add_le_add_right twice _
      _ = (2 + (D + 1)) * rows := (Nat.add_mul 2 (D + 1) rows).symm
      _ = _ := congrArg (fun value : Nat => value * rows) (by omega)
  have carry : originalLateNonpatchAdviceBudget p κ c S D rows ≤
      rows * (fixed + scalars * w + κ * w * (D + 3)) := by
    change fixed + scalars * w + κ * w * (2 + (D + 1) * rows) ≤ _
    have whole : fixed + scalars * w ≤ rows * (fixed + scalars * w) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (fixed + scalars * w) rowsOne
    have var : κ * w * (2 + (D + 1) * rows) ≤ rows * (κ * w * (D + 3)) := by
      calc
        _ ≤ κ * w * ((D + 3) * rows) := Nat.mul_le_mul_left _ fields
        _ = _ := by ac_rfl
    calc
      _ ≤ rows * (fixed + scalars * w) + rows * (κ * w * (D + 3)) :=
        Nat.add_le_add whole var
      _ = _ := (Nat.mul_add rows (fixed + scalars * w) (κ * w * (D + 3))).symm
  calc
    _ ≤ (4 * den) * (rows * (fixed + scalars * w + κ * w * (D + 3))) :=
      Nat.mul_le_mul_left _ carry
    _ ≤ (4 * den) * (rows * (P * (w * w))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ leafMetadata)
    _ = rows * (C * (w * w)) := by unfold C; ac_rfl
    _ ≤ rows * 2 ^ leafExp := Nat.mul_le_mul_left rows leafPay

end TwoTapes.TrailingInput
