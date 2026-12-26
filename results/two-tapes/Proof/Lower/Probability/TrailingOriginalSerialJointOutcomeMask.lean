module

public import TrailingSerialAbsoluteWindowHorizon
public import FairPrefixMaskOriginalWordCensus
public import FairPrefixMaskTabulate
public import AdaptiveInitFiniteOutcomeListLaw

@[expose] public section

/-! The exact literal successful whole-output predicate at finite
fuel is a genuine prefix mask, with the same original finite census. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.AdaptiveCube FairPrefixMasks

theorem trailing_original_serial_joint_outcome_finite_mask
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut K : Nat) (s : TrailingState p Q Sym Cmd)
    (accept : Option (TrailingState p Q Sym Cmd × List (TrailingReport p Cmd Reply)) → Bool) :
    ∃ mask : Mask K,
      (∀ x : Nat → Bool, eval mask x 0 =
        accept (runTrailingSerialToReply M source x cut K 0 s)) ∧
      count mask = countOn (fun w => accept
        (runTrailingSerialToReply M source (readAt w) cut K 0 s)) (words K) := by
  let bit (x : Nat → Bool) := accept (runTrailingSerialToReply M source x cut K 0 s)
  have locality (x y : Nat → Bool) (agree : ∀ j, j < K → x j = y j) :
      bit x = bit y := by
    apply congrArg accept
    apply Option.ext
    intro out
    constructor
    · intro seen
      exact trailing_serial_fixed_cut_absolute_window_completion M source x y
        cut K K 0 s out (Nat.le_refl K)
        (fun j _ inside => agree j (by simpa only [Nat.zero_add] using inside)) seen
    · intro seen
      exact trailing_serial_fixed_cut_absolute_window_completion M source y x
        cut K K 0 s out (Nat.le_refl K)
        (fun j _ inside => (agree j (by simpa only [Nat.zero_add] using inside)).symm) seen
  let mask := tabulatePrefix K bit
  have replay (x : Nat → Bool) : eval mask x 0 = bit x :=
    eval_tabulatePrefix_of_locality K bit x locality
  refine ⟨mask,replay,?_⟩
  rw [count_eq_original_word_filter]
  change countOn (fun w => eval mask (readAt w) 0) (words K) =
    countOn (fun w => bit (readAt w)) (words K)
  exact countOn_congr_on _ _ _ (fun w _ => replay (readAt w))

end TwoTapes.TrailingInput
