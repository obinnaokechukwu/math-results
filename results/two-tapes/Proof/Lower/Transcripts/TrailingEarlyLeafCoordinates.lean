module

public import StagedLeafCommands

@[expose] public section

/-! Early-mode advice needs local leaf count rows, not an absolute origin. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- At an aligned child start, the original stage is exactly the
child-relative stage with the original leaf counts viewed at their
consecutive local row indices. -/
theorem early_local_leaf_command_is_original {κ : Nat} (globalCounts : Nat → Fin κ → Nat)
    (queryBase leafLen firstLeaf localStage : Nat) (hLeaf : 0 < leafLen) :
    sourceLeafCommand (fun k => globalCounts (firstLeaf + k)) 0 leafLen localStage =
      sourceLeafCommand globalCounts queryBase leafLen (queryBase + firstLeaf * leafLen + localStage) := by
  have index : queryBase + firstLeaf * leafLen + localStage - queryBase =
      firstLeaf * leafLen + localStage := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  have row : (firstLeaf * leafLen + localStage) / leafLen = firstLeaf + localStage / leafLen := by
    rw [Nat.mul_comm firstLeaf leafLen, Nat.mul_add_div hLeaf]
  have slot : (firstLeaf * leafLen + localStage) % leafLen = localStage % leafLen :=
    Nat.mul_add_mod' firstLeaf leafLen localStage
  simp only [sourceLeafCommand, Nat.sub_zero, index, row, slot]

private theorem source_slice_at_fixed_shift {Cmd : Type} (localSource originalSource : Nat → Cmd)
    (shift : Nat) (related : ∀ j, localSource j = originalSource (shift + j))
    (first m : Nat) :
    sourceCommandSlice localSource first m = sourceCommandSlice originalSource (shift + first) m := by
  induction m generalizing first with
  | zero => rfl
  | succ n ih =>
    change localSource first :: sourceCommandSlice localSource (first + 1) n =
      originalSource (shift + first) :: sourceCommandSlice originalSource (shift + first + 1) n
    rw [related first, ih (first + 1), Nat.add_assoc shift first 1]

/-- The honest local row advice decodes the real original child slice.
The decoder side knows only its local start, counts and leaf length;
neither original absolute query origin nor original absolute first leaf
is part of its wire or an input to that decoding call. -/
theorem early_local_leaf_advice_reconstructs_original_span {κ : Nat}
    (globalCounts : Nat → Fin κ → Nat) (queryBase leafLen firstLeaf m : Nat)
    (counts : Array (Fin κ → Nat)) (hLeaf : 0 < leafLen)
    (valid : ∀ j, ValidLeafCounts leafLen (globalCounts j))
    (givenRows : ∀ j < m, counts[j / leafLen]? = some (globalCounts (firstLeaf + j / leafLen))) :
    decodeChildCommands 0 leafLen 0 m ⟨0, counts⟩ =
      some ((sourceCommandSlice (sourceLeafCommand globalCounts queryBase leafLen)
        (queryBase + firstLeaf * leafLen) m).toArray) := by
  let relativeCounts (j : Nat) := globalCounts (firstLeaf + j)
  have exactDecoded := decode_child_commands_correct relativeCounts 0 leafLen 0 m
    (⟨0, counts⟩ : LeafPopAdvice κ) hLeaf (Nat.le_refl 0)
    (by
      intro j h
      have yes : 0 ≤ j / leafLen ∧ counts[j / leafLen]? = some (relativeCounts (j / leafLen)) :=
        ⟨Nat.zero_le _, givenRows j h⟩
      simpa only [Nat.zero_add, Nat.sub_zero] using yes)
    (fun j => valid (firstLeaf + j))
  have shift := source_slice_at_fixed_shift (sourceLeafCommand relativeCounts 0 leafLen)
    (sourceLeafCommand globalCounts queryBase leafLen) (queryBase + firstLeaf * leafLen)
    (fun j => early_local_leaf_command_is_original globalCounts queryBase leafLen firstLeaf j hLeaf) 0 m
  have sliceEq : sourceCommandSlice (sourceLeafCommand relativeCounts 0 leafLen) 0 m =
      sourceCommandSlice (sourceLeafCommand globalCounts queryBase leafLen)
        (queryBase + firstLeaf * leafLen) m := by
    simpa only [Nat.add_zero] using shift
  rw [exactDecoded, sliceEq]

end TwoTapes.TrailingInput
