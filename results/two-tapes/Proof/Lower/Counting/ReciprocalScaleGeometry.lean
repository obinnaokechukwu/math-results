module

public import FixedGridRareArithmetic

import AlphaAdviceBudget

@[expose] public section

/-! Exact power-of-two granularities and finite exceptional margin. -/

namespace TwoTapes.WindowList

open TwoTapes.AlphaAdviceBudget
open TwoTapes.FixedGridRareArithmetic

def reciprocalLevelBlocks (g e : Nat) : Nat := 2 ^ (e - (7 + 2 * g))

theorem reciprocal_dyadic_multiple_of_eight (g : Nat) (hg : 3 ≤ g) :
    2 ^ g = 8 * 2 ^ (g - 3) ∧ (0 : Nat) < 2 ^ (g - 3) := by
  constructor
  · change 2 ^ g = 2 ^ 3 * 2 ^ (g - 3)
    rw [← Nat.pow_add 2 3 (g - 3), Nat.add_sub_of_le hg]
  · exact Nat.pow_pos (by decide)

theorem reciprocal_dyadic_scale_granularity (g e : Nat) (h : 7 + 2 * g ≤ e) :
    2 ^ e = 64 * (2 * (reciprocalLevelBlocks g e * (2 ^ g) ^ 2)) := by
  let E := reciprocalLevelBlocks g e
  have hExp : (7 + 2 * g) + (e - (7 + 2 * g)) = e := Nat.add_sub_of_le h
  calc
    _ = 2 ^ (7 + 2 * g) * E := by
      change 2 ^ e = 2 ^ (7 + 2 * g) * 2 ^ (e - (7 + 2 * g))
      rw [← Nat.pow_add 2 (7 + 2 * g) _, hExp]
    _ = (2 ^ 7 * (2 ^ g) ^ 2) * E := by
      rw [Nat.pow_add 2 7 (2 * g), ← Nat.pow_mul 2 g 2, Nat.mul_comm g 2]
    _ = _ := by
      rw [show (2 : Nat) ^ 7 = 64 * 2 from rfl]
      change (64 * 2 * (2 ^ g) ^ 2) * E = 64 * (2 * (E * (2 ^ g) ^ 2))
      ac_rfl

def exactSourceScaleExp (p leafExp DExp level : Nat) : Nat :=
  leafExp + (DExp * (2 * p + 4)) * level

theorem exact_source_scale_is_power (p leafExp DExp level : Nat) :
    (2 ^ leafExp) * (branching p (2 ^ DExp)) ^ level =
      2 ^ exactSourceScaleExp p leafExp DExp level := by
  unfold branching exactSourceScaleExp
  rw [← Nat.pow_mul 2 DExp (2 * p + 4), ← Nat.pow_mul 2 (DExp * (2 * p + 4)) level,
    ← Nat.pow_add 2 leafExp ((DExp * (2 * p + 4)) * level)]

/-- All actual scales simultaneously meet the exact local-tail divisibility
cut and the global S+1 advice-scale inequality once the leaf scale does. -/
theorem actual_source_scale_reciprocal_ready (p leafExp DExp level S g : Nat)
    (hGranular : 7 + 2 * g ≤ leafExp) (hLeaf : S / 2 ≤ leafExp)
    (hHalf : 4 ≤ S / 2) (hLarge : 3 * (512 * (2 ^ g) ^ 2) ≤ S / 2) :
    let m := (2 ^ leafExp) * branching p (2 ^ DExp) ^ level
    (2 ^ leafExp) ≤ m ∧
    (512 * (2 ^ g) ^ 2) * (S + 1) ≤ m ∧
    m = 64 * (2 * (reciprocalLevelBlocks g (exactSourceScaleExp p leafExp DExp level) *
      (2 ^ g) ^ 2)) := by
  let n := S / 2
  let E := exactSourceScaleExp p leafExp DExp level
  let den := 512 * (2 ^ g) ^ 2
  have hLeafExp : leafExp ≤ E := Nat.le_add_right _ _
  have hN : n ≤ E := Nat.le_trans hLeaf hLeafExp
  have hLinear : S + 1 ≤ 3 * n := by dsimp only [n]; omega
  have hCut : den * (S + 1) ≤ 2 ^ E := by
    calc
      _ ≤ den * (3 * n) := Nat.mul_le_mul_left _ hLinear
      _ = (3 * den) * n := by ac_rfl
      _ ≤ n * n := Nat.mul_le_mul_right n hLarge
      _ = n ^ 2 := (Nat.pow_two n).symm
      _ ≤ 2 ^ n := square_le_two_pow_from_four n hHalf
      _ ≤ _ := Nat.pow_le_pow_right (by decide : (0 : Nat) < 2) hN
  have hPow : (2 ^ leafExp) * branching p (2 ^ DExp) ^ level = 2 ^ E :=
    exact_source_scale_is_power p leafExp DExp level
  change 2 ^ leafExp ≤ (2 ^ leafExp) * branching p (2 ^ DExp) ^ level ∧
    den * (S + 1) ≤ (2 ^ leafExp) * branching p (2 ^ DExp) ^ level ∧
    (2 ^ leafExp) * branching p (2 ^ DExp) ^ level =
      64 * (2 * (reciprocalLevelBlocks g E * (2 ^ g) ^ 2))
  rw [hPow]
  exact ⟨Nat.pow_le_pow_right (by decide : (0 : Nat) < 2) hLeafExp, hCut,
    reciprocal_dyadic_scale_granularity g E (Nat.le_trans hGranular hLeafExp)⟩

/-- Under the exact large-scale inequalities, the exceptional-data term
is at most the inverse of any fixed positive integer denominator.
There is no limit operation or acceptance-conditioned denominator. -/
theorem reciprocal_eta_margin (κ S D mMin den mass : Nat)
    (hD : 0 < D) (hHalf : 4 ≤ S / 2)
    (hCut : 6 * den * κ ≤ S / 2) (hMin : 2 ^ (S / 2) ≤ mMin)
    (hEta : mass * 2 ^ (2 * D * mMin) ≤ κ * S * 2 ^ (κ * 2 ^ S + 1)) :
    den * mass ≤ 2 ^ (κ * 2 ^ S) := by
  let n := S / 2
  let W := 2 ^ (κ * 2 ^ S)
  let A := 2 ^ (2 * D * mMin)
  have hLinear : S ≤ 3 * n := by dsimp only [n]; omega
  have hSquare : n ^ 2 ≤ 2 ^ n := square_le_two_pow_from_four n hHalf
  have hNmin : n ≤ mMin := by
    calc
      _ = 1 * n := (Nat.one_mul _).symm
      _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
      _ = n ^ 2 := (Nat.pow_two n).symm
      _ ≤ 2 ^ n := hSquare
      _ ≤ _ := hMin
  have hExponent : n ≤ 2 * D * mMin := by
    calc
      _ ≤ mMin := hNmin
      _ = 1 * mMin := (Nat.one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right mMin (by omega)
  have hSmall : den * (κ * S * 2) ≤ A := by
    have hConst : (6 : Nat) = 2 * 3 := rfl
    calc
      _ = (2 * den * κ) * S := by ac_rfl
      _ ≤ (2 * den * κ) * (3 * n) := Nat.mul_le_mul_left _ hLinear
      _ = (6 * den * κ) * n := by rw [hConst]; ac_rfl
      _ ≤ n * n := Nat.mul_le_mul_right n hCut
      _ = n ^ 2 := (Nat.pow_two n).symm
      _ ≤ 2 ^ n := hSquare
      _ ≤ _ := Nat.pow_le_pow_right (by decide : (0 : Nat) < 2) hExponent
  have hScaled : (den * mass) * A ≤ W * A := by
    calc
      _ = den * (mass * A) := Nat.mul_assoc _ _ _
      _ ≤ den * (κ * S * 2 ^ (κ * 2 ^ S + 1)) := Nat.mul_le_mul_left _ hEta
      _ = W * (den * (κ * S * 2)) := by
        rw [Nat.pow_succ 2 (κ * 2 ^ S)]
        change den * (κ * S * (W * 2)) = W * (den * (κ * S * 2))
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hSmall
  exact Nat.le_of_mul_le_mul_right hScaled (Nat.pow_pos (by decide : (0 : Nat) < 2))

end TwoTapes.WindowList
