module

public import TrailingOriginalSerialAmbientOutcomeCount
public import TrailingOriginalEarlyWrongCountOn

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.AdaptiveCube

/-- Count the actual historical chronological wrong mask in the full physical
rectangular word census. The designated early cutoff is not the physical stride. -/
theorem trailing_original_early_wrong_mask_ambient_count
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d T K : Nat) (inside : d < T) (s : TrailingState p Q Sym Cmd)
    (reset : s.work.header.nextCoin = 0) (truth : Reply) :
    FairPrefixMasks.count (trailingOriginalEarlyWrongMask M source d K s truth) * 2^(T*K) =
      countOn (fun w => originalEarlyWrongBit d truth
        (runTrailingToReply M source (fun i j => readAt w (j*T+i)) (d+1) K s))
        (words (T*K)) * 2^K := by
  rw [trailing_original_early_wrong_mask_countOn M source d K s truth]
  exact trailing_original_serial_outcome_count_column_major_ambient M source
    (d+1) T K K (Nat.succ_le_of_lt inside) s (by simp [reset]) (originalEarlyWrongBit d truth)

/-- Transfer an explicit serial wrong-mask bound to the actual same-run
rectangular marginal. This does not supply a numerical serial bound. -/
theorem trailing_original_early_wrong_mask_upper_ambient
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d T K : Nat) (inside : d < T) (s : TrailingState p Q Sym Cmd)
    (reset : s.work.header.nextCoin = 0) (truth : Reply) (num den : Nat)
    (serialUpper :
      den * FairPrefixMasks.count (trailingOriginalEarlyWrongMask M source d K s truth) ≤
        num * 2^K) :
    den * countOn (fun w => originalEarlyWrongBit d truth
        (runTrailingToReply M source (fun i j => readAt w (j*T+i)) (d+1) K s))
        (words (T*K)) ≤ num * 2^(T*K) := by
  have law := trailing_original_early_wrong_mask_ambient_count M source d T K inside s reset truth
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide) : 0 < 2^K)
  rw [Nat.mul_assoc, ← law, ← Nat.mul_assoc]
  calc
    _ ≤ (num * 2^K) * 2^(T*K) := Nat.mul_le_mul_right _ serialUpper
    _ = _ := by ac_rfl

end TwoTapes.TrailingInput
