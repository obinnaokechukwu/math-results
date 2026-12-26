module

public import Init

@[expose] public section

namespace TwoTapes.TrailingInput

/-- Uniform bit width for the actual absolute child start, bounded
input cursor, relative head coordinates, and both relative patch
endpoints. It is not permitted to hide the absolute start in the
choice of a different abstract decoder for each parent. -/
theorem trailing_original_late_header_fields_fit
    (S N T radius lo width cursor : Nat) (sourceSize : N = 2 ^ S)
    (scalePos : 0 < S) (cutFits : lo + width ≤ T) (extent : T < 4 * N) (radiusFits : radius ≤ N) :
    lo < 2 ^ (S + 2) ∧ min cursor T < 2 ^ (S + 2) ∧
    (∀ h : Fin (3 * radius + 1), h.val < 2 ^ (S + 2)) ∧
    (∀ endpoint : Fin (3 * radius + 2), endpoint.val < 2 ^ (S + 2)) := by
  have bits : 2 ^ (S + 2) = 4 * N := by
    rw [show S + 2 = (S + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ, ← sourceSize]
    omega
  have large : 2 ≤ N := by
    rw [sourceSize]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) scalePos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bits]; omega
  · rw [bits]; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) extent
  · intro h
    have inWidth := h.isLt
    rw [bits]
    omega
  · intro point
    have inWidth := point.isLt
    rw [bits]
    omega

/-- One mode bit plus precisely the described strip symbols (here β
bits per actual alphabet letter). It fits the manuscript's literal
description coefficient with room for the early mode. -/
theorem trailing_original_late_parent_strip_description_bound
    (p β κ radius : Nat) (radiusPos : 0 < radius) :
    1 + p * (3 * radius + 1) * β ≤ (4 * p * β + κ + 4) * radius := by
  have strip : 3 * radius + 1 ≤ 4 * radius := by omega
  have work : p * (3 * radius + 1) * β ≤ (4 * p * β) * radius := by
    calc
      _ ≤ p * (4 * radius) * β :=
        Nat.mul_le_mul_right β (Nat.mul_le_mul_left p strip)
      _ = _ := by ac_rfl
  have extra : 1 ≤ (κ + 4) * radius := by
    have q := Nat.mul_le_mul_right radius (show 1 ≤ κ + 4 by omega)
    rw [Nat.one_mul] at q
    exact Nat.le_trans radiusPos q
  rw [show 4 * p * β + κ + 4 = 4 * p * β + (κ + 4) by omega, Nat.add_mul]
  omega

/-- Exact reserve arithmetic for the real original finite patch
symbols and the remaining physical decoder fields. The first
premise is precisely the original measured overlap allowance;
the second is the actual remaining scalar/profile budget, which
must be derived at the paper's source scales by a separate step. -/
theorem trailing_original_late_total_advice_bound
    (p β den width paid localCount other bits : Nat) (tapes : 0 < p)
    (smaller : localCount ≤ paid)
    (overlap : ((4 * den) * (p * β + 1)) * paid ≤ width)
    (remaining : (4 * den) * other ≤ 3 * width)
    (encoded : bits ≤ β * localCount + other) :
    den * bits ≤ width := by
  have alph : β ≤ p * β + 1 := by
    have first := Nat.mul_le_mul_right β tapes
    rw [Nat.one_mul] at first
    exact Nat.le_trans first (Nat.le_add_right _ _)
  have payload : β * localCount ≤ (p * β + 1) * paid :=
    Nat.mul_le_mul alph smaller
  have overlap' : (4 * den) * ((p * β + 1) * paid) ≤ width := by
    rw [← Nat.mul_assoc]
    exact overlap
  have pay : (4 * den) * (β * localCount) ≤ width :=
    Nat.le_trans (Nat.mul_le_mul_left _ payload) overlap'
  have all := Nat.mul_le_mul_left (4 * den) encoded
  rw [Nat.mul_add, Nat.mul_assoc 4 den bits] at all
  omega

end TwoTapes.TrailingInput
