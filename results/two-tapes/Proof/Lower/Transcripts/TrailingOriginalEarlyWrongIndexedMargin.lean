module

public import TrailingLiteralAmbientProbeIndex
public import TrailingOriginalEarlyWrongMaskAmbient

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.AdaptiveCube TwoTapes.ReplyCutResource

/-- The indexed row sees the exact literal physical probe on the same
full rectangular population. No sample order, uniqueness, or error
probability is supplied by the indexing step. -/
theorem trailing_original_early_wrong_mask_upper_literal_index
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d T K : Nat) (inside : d < T) (s : TrailingState p Q Sym Cmd)
    (reset : s.work.header.nextCoin = 0) (truth : Reply) (num den : Nat)
    (serialUpper :
      den * FairPrefixMasks.count (trailingOriginalEarlyWrongMask M source d K s truth) ≤
        num * 2 ^ K) :
    den * indexEventCount (fun i : Fin (words (T * K)).length =>
      trailingDesignatedProbeWrong M source
        (trailingLiteralAmbientCoinTable T (words (T * K)) i) d K s truth) ≤
      num * (words (T * K)).length := by
  have wordLength (n : Nat) : (words n).length = 2 ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [words, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]
  rw [trailing_literal_ambient_designated_probe_wrong_count M source T d K s truth
    (words (T * K)), wordLength]
  exact trailing_original_early_wrong_mask_upper_ambient M source d T K inside s reset truth
    num den serialUpper

end TwoTapes.TrailingInput
