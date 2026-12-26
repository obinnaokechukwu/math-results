module

public import TrailingOriginalGrossAccuracyRow

import ReplyCutResourceCore

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.ReplyCutResource

theorem trailing_canonical_fair_probe_inside {half H N T : Nat} (q : Nat)
    (queryWidth : (2 * half) ^ H * (4 * q) = N) (covered : N + N ≤ T)
    (v : Parent (2 * half) H) (j : Fin (2 * half)) :
    let m := childWidth (2 * half) H (4 * q) v.1
    let lo := parentStart (2 * half) H (4 * q) N v + j.val * m
    ∀ i : Fin (m / 64), trailingSelectedAbsoluteOrdinal lo q (m / 64) i < T := by
  let b := 2 * half
  let m := childWidth b H (4 * q) v.1
  let start := parentStart b H (4 * q) 0 v
  have parentEnds : start + b * m ≤ b ^ H * (4 * q) := by
    change (0 + v.2.val * (b * m)) + b * m ≤ b ^ H * (4 * q)
    rw [Nat.zero_add, ← Nat.succ_mul]
    calc
      _ ≤ b ^ v.1.val * (b * m) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt v.2.isLt)
      _ = _ := exact_level_query_width b H (4 * q) v.1
  have childEnds : start + j.val * m + m ≤ b ^ H * (4 * q) := by
    calc
      _ = start + (j.val * m + m) := Nat.add_assoc start (j.val * m) m
      _ = start + (j.val + 1) * m :=
        congrArg (fun n : Nat => start + n) (Nat.succ_mul j.val m).symm
      _ ≤ start + b * m := Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)) _
      _ ≤ _ := parentEnds
  let lo := parentStart b H (4 * q) N v + j.val * m
  have startShift : lo + m = N + (start + j.val * m + m) := by
    unfold lo start parentStart
    rw [Nat.zero_add]
    ac_rfl
  have childCovered : lo + m ≤ T := by
    rw [startShift]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans childEnds (Nat.le_of_eq queryWidth)) N) covered
  exact trailing_selected_absolute_inside_covered_child lo m q T childCovered

end TwoTapes.TrailingInput
