module

public import FixedGridRareArithmetic

import AlphaAdviceBudget

@[expose] public section

/-! Exact integer rounding of the paper's N,S,D,b,H,n0 and rate reserve. -/

namespace TwoTapes.WindowList

open TwoTapes.FixedGridRareArithmetic
open TwoTapes.AlphaAdviceBudget

def horizonS (T : Nat) : Nat := Nat.log2 (T / 2)

def ceilBinaryLog (S : Nat) : Nat :=
  if S ≤ 1 then 0 else Nat.log2 (S - 1) + 1

def lowerBranchLog (S p : Nat) : Nat := (2 * p + 4) * ceilBinaryLog S

def lowerDepth (S p : Nat) : Nat := S / (2 * lowerBranchLog S p)

def lowerLeafExponent (S p : Nat) : Nat := S - lowerDepth S p * lowerBranchLog S p

theorem lower_horizon_exact_rounding (T : Nat) (hT : 2 ≤ T) :
    let S := horizonS T
    let N := 2 ^ S
    2 * N ≤ T ∧ T < 4 * N ∧ ∀ e : Nat, 2 * 2 ^ e ≤ T → e ≤ S := by
  let S := horizonS T
  let N := 2 ^ S
  have hHalf : T / 2 ≠ 0 := by omega
  have hFloor : N ≤ T / 2 := Nat.log2_self_le hHalf
  have hNext : T / 2 < 2 * N := by
    have hh : T / 2 < 2 ^ (S + 1) := Nat.lt_log2_self
    rw [Nat.pow_succ 2 S, Nat.mul_comm N 2] at hh
    exact hh
  change 2 * N ≤ T ∧ T < 4 * N ∧ ∀ e : Nat, 2 * 2 ^ e ≤ T → e ≤ S
  refine ⟨?_, ?_, fun e he => ?_⟩
  · calc
      _ ≤ 2 * (T / 2) := Nat.mul_le_mul_left _ hFloor
      _ = (T / 2) * 2 := Nat.mul_comm _ _
      _ ≤ _ := Nat.div_mul_le_self _ _
  · have h := (Nat.div_lt_iff_lt_mul (by decide : (0 : Nat) < 2)).mp hNext
    calc
      _ < (2 * N) * 2 := h
      _ = _ := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
  · have leHalf : (2 : Nat) ^ e ≤ T / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < (2 : Nat))).mpr
      (by simpa only [Nat.mul_comm (2 ^ e) 2] using he)
    exact (Nat.le_log2 hHalf).mpr leHalf

theorem lower_dyadic_d_rounding (S : Nat) (hS : 2 ≤ S) :
    0 < ceilBinaryLog S ∧ S ≤ 2 ^ ceilBinaryLog S ∧ 2 ^ ceilBinaryLog S < 2 * S := by
  have hDef : ceilBinaryLog S = (S - 1).log2 + 1 := by
    unfold ceilBinaryLog
    rw [ite_eq_right (by omega : ¬S ≤ 1)]
  rw [hDef]
  let e := (S - 1).log2
  have hn : S - 1 ≠ 0 := by omega
  have hFloor : 2 ^ e ≤ S - 1 := Nat.log2_self_le hn
  have hNext : S - 1 < 2 ^ (e + 1) := Nat.lt_log2_self
  refine ⟨Nat.zero_lt_succ _, ?_, ?_⟩
  · change S ≤ 2 ^ (e + 1)
    calc
      S = (S - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ S)).symm
      _ ≤ _ := Nat.succ_le_of_lt hNext
  · change 2 ^ (e + 1) < 2 * S
    rw [Nat.pow_succ 2 e]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 2 hFloor) (by omega)

theorem lower_branch_log_exact (S p : Nat) :
    Nat.log2 (branching p (2 ^ ceilBinaryLog S)) = lowerBranchLog S p := by
  unfold branching lowerBranchLog
  rw [← Nat.pow_mul 2 (ceilBinaryLog S) (2 * p + 4), Nat.log2_two_pow,
    Nat.mul_comm (ceilBinaryLog S) (2 * p + 4)]

private theorem twice_depth_used_le (S p : Nat) :
    2 * (lowerDepth S p * lowerBranchLog S p) ≤ S := by
  let B := lowerBranchLog S p
  let H := lowerDepth S p
  have h := Nat.div_mul_le_self S (2 * B)
  calc
    _ = H * (2 * B) := by change 2 * (H * B) = _; ac_rfl
    _ ≤ _ := h

/-- The exact tree coarsening preserves all N stages, has n0 at least
sqrt(N) (proved by a square inequality), and stays in the rate reserve
H*R≤b. No rates or labels are rounded. -/
theorem lower_exact_tree_scale (S p : Nat) (hS : 2 ≤ S) :
    let e := ceilBinaryLog S
    let D := 2 ^ e
    let b := branching p D
    let H := lowerDepth S p
    let L := lowerLeafExponent S p
    let n₀ := 2 ^ L
    b ^ H * n₀ = 2 ^ S ∧
    2 ^ S ≤ n₀ ^ 2 ∧ 2 ^ (S / 2) ≤ n₀ ∧
    H ≤ D ∧ H * labelRadius p D ≤ b := by
  let e := ceilBinaryLog S
  let D := 2 ^ e
  let b := branching p D
  let B := lowerBranchLog S p
  let H := lowerDepth S p
  let L := lowerLeafExponent S p
  let leaf := 2 ^ L
  have hDys := lower_dyadic_d_rounding S hS
  have hSpend : 2 * (H * B) ≤ S := twice_depth_used_le S p
  have hLeafAdd : H * B + L = S := Nat.add_sub_of_le (by omega)
  have hExponent : S ≤ 2 * L := by change S ≤ 2 * (S - H * B); omega
  have hHalf : S / 2 ≤ L := by omega
  have hH : H ≤ D := Nat.le_trans (Nat.div_le_self _ _) hDys.2.1
  have hFact : (e * (2 * p + 4)) * H = H * B := by
    change (e * (2 * p + 4)) * H = H * ((2 * p + 4) * e)
    ac_rfl
  change b ^ H * leaf = 2 ^ S ∧ 2 ^ S ≤ leaf ^ 2 ∧ 2 ^ (S / 2) ≤ leaf ∧
    H ≤ D ∧ H * labelRadius p D ≤ b
  refine ⟨?_, ?_, Nat.pow_le_pow_right (by decide) hHalf, hH, ?_⟩
  · change ((2 ^ e) ^ (2 * p + 4)) ^ H * 2 ^ L = _
    rw [← Nat.pow_mul 2 e (2 * p + 4), ← Nat.pow_mul 2 (e * (2 * p + 4)) H, hFact,
      ← Nat.pow_add 2 (H * B) L, hLeafAdd]
  · change 2 ^ S ≤ (2 ^ L) ^ 2
    rw [← Nat.pow_mul 2 L 2, Nat.mul_comm L 2]
    exact Nat.pow_le_pow_right (by decide) hExponent
  · calc
      _ ≤ D * labelRadius p D := Nat.mul_le_mul_right _ hH
      _ = _ := by
        change D * D ^ (2 * p + 3) = D ^ (2 * p + 4)
        calc
          _ = D ^ (2 * p + 3) * D := Nat.mul_comm _ _
          _ = D ^ ((2 * p + 3) + 1) := (Nat.pow_succ D (2 * p + 3)).symm
          _ = _ := by rw [show (2 * p + 3) + 1 = 2 * p + 4 by omega]

/-- H=floor(S/(2 log b)) satisfies the exact cross-multiplied
source lower estimate whenever at least one level fits. -/
theorem lower_depth_large_enough (S p : Nat) (hS : 2 ≤ S)
    (hLarge : 2 * lowerBranchLog S p ≤ S) :
    S ≤ (4 * lowerBranchLog S p) * lowerDepth S p := by
  let B := lowerBranchLog S p
  let H := lowerDepth S p
  have hb : 0 < B := Nat.mul_pos (by omega) (lower_dyadic_d_rounding S hS).1
  have hDen : 0 < 2 * B := by omega
  have hPos : 1 ≤ H := by
    apply (Nat.le_div_iff_mul_le hDen).mpr
    simpa only [Nat.one_mul] using hLarge
  have hRem : S % (2 * B) < 2 * B := Nat.mod_lt _ hDen
  have hCut : (2 * B) * H + S % (2 * B) = S := Nat.div_add_mod S (2 * B)
  have hBlock : 2 * B ≤ (2 * B) * H := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * B) hPos
  calc
    S ≤ (2 * B) * H + 2 * B := by omega
    _ ≤ (2 * B) * H + (2 * B) * H := Nat.add_le_add_left hBlock _
    _ = _ := by
      change ((2 * B) * H + (2 * B) * H) = (4 * B) * H
      rw [← Nat.two_mul ((2 * B) * H)]
      rw [show (4 : Nat) = 2 * 2 from rfl]
      ac_rfl

/-- Explicit sufficient large-S threshold for the depth and leaf
divisibility (the source only needs this eventually). -/
theorem lower_branch_reserve_eventually (S p : Nat) (hS : 2 ≤ S)
    (hBig : 4 * ((2 * p + 4) + 1) ≤ (S - 1).log2) :
    2 * lowerBranchLog S p + 4 ≤ S := by
  let P := 2 * p + 4
  let l := (S - 1).log2
  have hL : 4 ≤ l := by dsimp only [P, l] at hBig ⊢; omega
  have hCeil : ceilBinaryLog S = l + 1 := by
    unfold ceilBinaryLog
    rw [ite_eq_right (by omega : ¬ S ≤ 1)]
  have hs : S - 1 ≠ 0 := by omega
  have hScale : 2 ^ l ≤ S - 1 := Nat.log2_self_le hs
  have hQuad := square_le_two_pow_from_four l hL
  have hLinear : l + 1 ≤ 2 * l := by omega
  have hLeft : 2 * (P * (l + 1)) ≤ (4 * P) * l := by
    calc
      _ ≤ 2 * (P * (2 * l)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left P hLinear)
      _ = _ := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
  have hRight : (4 * P) * l + 4 ≤ (4 * (P + 1)) * l := by
    calc
      _ ≤ (4 * P) * l + 4 * l := Nat.add_le_add_left (by omega) _
      _ = _ := by rw [Nat.mul_add 4 P 1, Nat.mul_one, Nat.add_mul]
  have hToSquare : (4 * (P + 1)) * l ≤ l ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right l hBig
  change 2 * (P * ceilBinaryLog S) + 4 ≤ S
  rw [hCeil]
  exact Nat.le_trans (Nat.add_le_add_right hLeft 4)
    (Nat.le_trans hRight (Nat.le_trans hToSquare (Nat.le_trans hQuad (Nat.le_trans hScale (Nat.sub_le _ _)))))

end TwoTapes.WindowList
