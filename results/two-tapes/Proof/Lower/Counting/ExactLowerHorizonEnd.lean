module

public import ExactLowerHorizonScale

@[expose] public section

/-! Independent closing arithmetic for the actual staged source horizon. -/

namespace TwoTapes.WindowList

open TwoTapes.FixedGridRareArithmetic

/-- The concrete leaf unit exists before assembling the source. This
uses the paper's exact floor depth and cuts, not an additional
divisibility assumption on the queried word length. -/
theorem lower_leaf_unit_exact (S p : Nat) (hS : 12 ≤ S)
    (hLarge : 2 * lowerBranchLog S p + 4 ≤ S) :
    let b := branching p (2 ^ ceilBinaryLog S)
    let leaf := 2 ^ lowerLeafExponent S p
    (4 * b) ∣ leaf ∧ 64 ∣ leaf ∧ 0 < leaf / (4 * b) ∧ 4 * b * (leaf / (4 * b)) = leaf := by
  let e := ceilBinaryLog S
  let D := 2 ^ e
  let b := branching p D
  let B := lowerBranchLog S p
  let L := lowerLeafExponent S p
  let leaf := 2 ^ L
  have hRoot := lower_exact_tree_scale S p (by omega)
  have hL : S / 2 ≤ L := by
    have hh : 2 ^ (S / 2) ≤ 2 ^ L := hRoot.2.2.1
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp hh
  have hDivExp : B + 2 ≤ L := by
    have hh : 2 * B + 4 ≤ S := hLarge
    omega
  have hSix : 6 ≤ L := by omega
  have hPow : b = 2 ^ B := by
    change (2 ^ e) ^ (2 * p + 4) = 2 ^ ((2 * p + 4) * e)
    rw [← Nat.pow_mul 2 e (2 * p + 4), Nat.mul_comm e (2 * p + 4)]
  have hFactor : 4 * b = 2 ^ (B + 2) := by
    rw [hPow, Nat.pow_add 2 B 2]
    exact Nat.mul_comm _ _
  have hDiv : 4 * b ∣ leaf := by
    rw [hFactor]
    exact Nat.pow_dvd_pow 2 hDivExp
  have hDiv64 : 64 ∣ leaf := by
    change 2 ^ 6 ∣ 2 ^ L
    exact Nat.pow_dvd_pow 2 hSix
  have hExact : (4 * b) * (leaf / (4 * b)) = leaf := by
    rw [Nat.mul_comm (4 * b) (leaf / (4 * b)), Nat.div_mul_cancel hDiv]
  have hUnit : 0 < leaf / (4 * b) := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, Nat.mul_zero] at hExact
    exact (Nat.ne_of_gt (Nat.pow_pos (by decide : (0 : Nat) < 2))) hExact.symm
  exact ⟨hDiv, hDiv64, hUnit, hExact⟩

/-- The explicit natural-number version of the final order-of-growth
conversion, with all roundings fixed as in the manuscript. Algebraic
cross multiplication avoids real-log library and floating arithmetic. -/
theorem lower_horizon_log_conversion (T p : Nat)
    (hS : 2 ≤ horizonS T) (hLarge : 2 * lowerBranchLog (horizonS T) p ≤ horizonS T) :
    T * T.log2 ≤
      ((64 * (2 * p + 4)) * (T.log2).log2) * ((2 ^ horizonS T) * lowerDepth (horizonS T) p) := by
  let S := horizonS T
  let N := 2 ^ S
  let L := T.log2
  let LL := L.log2
  let e := ceilBinaryLog S
  let B := lowerBranchLog S p
  let H := lowerDepth S p
  let P := 2 * p + 4
  have hT : 2 ≤ T := by
    by_cases hh : 2 ≤ T
    · exact hh
    · have hh0 : T / 2 = 0 := by omega
      change 2 ≤ Nat.log2 (T / 2) at hS
      simp only [hh0, Nat.log2_zero] at hS
      omega
  have hTpos : T ≠ 0 := by omega
  have hRound := lower_horizon_exact_rounding T hT
  have hN : N ≤ T := by
    have h := hRound.1
    change 2 * N ≤ T at h
    omega
  have hSle : S ≤ L := (Nat.le_log2 hTpos).mpr hN
  have hTlt : T < 2 ^ (S + 2) := by
    calc
      _ < 4 * N := hRound.2.1
      _ = _ := by rw [Nat.pow_add 2 S 2]; exact Nat.mul_comm _ _
  have hLlt : L < S + 2 := (Nat.log2_lt hTpos).mpr hTlt
  have hLle : L ≤ 2 * S := by omega
  let k := (S - 1).log2
  have hKdef : e = k + 1 := by
    unfold e ceilBinaryLog
    rw [ite_eq_right (by omega : ¬ S ≤ 1)]
  have hKle : k ≤ LL := by
    have hKpow : 2 ^ k ≤ S - 1 := Nat.log2_self_le (by omega)
    exact (Nat.le_log2 (by omega : L ≠ 0)).mpr (Nat.le_trans hKpow (by omega))
  have hLLpos : 1 ≤ LL := (Nat.le_log2 (by omega : L ≠ 0)).mpr (by change 2 ≤ L; omega)
  have hE : e ≤ 2 * LL := by omega
  have hB : B ≤ P * (2 * LL) := Nat.mul_le_mul_left _ hE
  have hH : S ≤ (4 * B) * H := lower_depth_large_enough S p hS hLarge
  change T * L ≤ ((64 * P) * LL) * (N * H)
  calc
    _ ≤ (4 * N) * (2 * S) := Nat.mul_le_mul (Nat.le_of_lt hRound.2.1) hLle
    _ ≤ (4 * N) * (2 * ((4 * B) * H)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hH)
    _ = (32 * B) * (N * H) := by rw [show (32 : Nat) = 4 * 2 * 4 from rfl]; ac_rfl
    _ ≤ (32 * (P * (2 * LL))) * (N * H) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB)
    _ = _ := by rw [show (64 : Nat) = 32 * 2 from rfl]; ac_rfl

end TwoTapes.WindowList
