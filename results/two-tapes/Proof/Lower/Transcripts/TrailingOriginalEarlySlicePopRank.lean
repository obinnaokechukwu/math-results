module

public import StagedSelectedOffsets
public import TrailingOriginalLogicalPopRanks

@[expose] public section

namespace TwoTapes.StagedDecoder

/-- The before-first finite advice builds the literal chronological
array of the original child. Counting pops in its half-open prefix
agrees with the original absolute query rank, including zero, without
counting the command at the endpoint. -/
theorem trailing_original_early_slice_prefix_same_pop_rank {κ : Nat}
    (source : Nat → QueryTuple κ) (i : Fin κ) (lo width span : Nat) (inside : span ≤ width) :
    prefixPopCount (sourceCommandSlice source lo width).toArray i span =
      sourcePopRank source i lo span := by
  induction span with
  | zero => rfl
  | succ k ih =>
    let array := (sourceCommandSlice source lo width).toArray
    have offset : k < width := Nat.lt_of_succ_le inside
    have entry : array[k]? = some (source (lo + k)) := by
      change ((sourceCommandSlice source lo width).toArray)[k]? = _
      rw [List.getElem?_toArray]
      exact sourceCommandSlice_get_index source lo width k offset
    have previous : prefixPopCount array i k = sourcePopRank source i lo k :=
      ih (Nat.le_of_lt offset)
    have increment : (if popAt array i k then 1 else 0) =
        (if source (lo + k) i = .pop then 1 else 0) := by
      unfold popAt
      rw [entry]
      by_cases h : source (lo + k) i = .pop
      · simp [h]
      · simp [h]
    change prefixPopCount array i k + (if popAt array i k then 1 else 0) =
      sourcePopRank source i lo k + (if source (lo + k) i = .pop then 1 else 0)
    rw [previous, increment]

/-- The offset returned by the exact original before-first wire for a
selected local stage is the same actual rank used by the true sample
triangle and the after-first physical decoder. -/
theorem trailing_original_early_selected_slice_same_pop_rank {κ : Nat}
    (source : Nat → QueryTuple κ) (i : Fin κ) (lo m q : Nat) (k : Fin (m / 64)) :
    selectedBitOffset q (m / 64) (sourceCommandSlice source lo m).toArray i k =
      sourcePopRank source i lo (selectedStage q (m / 64) k) := by
  have prefixWithin : selectedStage q (m / 64) k ≤ m := by
    have bound : 4 * (m / 64) ≤ m := by
      calc
        _ ≤ 64 * (m / 64) := Nat.mul_le_mul_right _ (by decide)
        _ = (m / 64) * 64 := Nat.mul_comm _ _
        _ ≤ m := Nat.div_mul_le_self m 64
    exact Nat.le_trans (Nat.le_of_lt (selectedStage_in_window q (m / 64) k)) bound
  exact trailing_original_early_slice_prefix_same_pop_rank source i lo m
    (selectedStage q (m / 64) k) prefixWithin

end TwoTapes.StagedDecoder
