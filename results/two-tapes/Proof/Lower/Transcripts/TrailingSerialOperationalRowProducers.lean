module

public import TrailingSerialCanonicalOperationalCap
public import TrailingSerialOperationalMeanTimeoutLink
public import AdaptiveInitActualCostWrongProjection

@[expose] public section

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder TwoTapes.AdaptiveCube FairPrefixMasks

/-- Convert an observed original finite-cylinder mass at some cap, not an
assumed infinite probability, to the exact correctness test of the literal
row. A different observable cap is permitted for each test. -/
theorem original_serial_correct_test_of_operational_cap
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d num den : Nat) (s : TrailingState p Q Sym Cmd) (truth : Reply)
    (positive : 0 < den)
    (operational : ∃ L : Nat, mkRat num den <
      ratWeight (serialCorrectMask M ⟨source, d, s, truth⟩ L)) :
    ∃ L : Nat, num * 2^L <
      countOn (originalSerialCorrectAtCapBit M source d L s truth) (words L) * den := by
  obtain ⟨L, mass⟩ := operational
  let test : SerialCorrectTest p Q Cmd Sym Reply := ⟨source, d, s, truth⟩
  have h := (serialCorrectMask_ratWeight_gt_iff_literal_countOn_cross
    M test L num den positive).mp mass
  have alias : literalSerialCorrectAtCapWord M test L =
      originalSerialCorrectAtCapBit M source d L s truth :=
    funext (literalSerialCorrectAtCapWord_eq_original M test L)
  exact ⟨L, by simpa only [alias] using h⟩

/-- The original billed cap is exactly the capped chronological word score.
In particular, a same-input operational finite mean pays the unmodified
serialUpper premise of the literal censored row. -/
theorem original_serial_score_upper_of_operational_mean
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (T K mean : Nat) (s : TrailingState p Q Sym Cmd)
    (bound : serialClippedRuntimeMeanRat M source T K s ≤ (mean : Rat)) :
    scoreTotal (fun w => originalOutcomeCost K
      (runTrailingSerialToReply M source (readAt w) T K 0 s)) (words K) ≤
      mean * 2^K := by
  have h := (serialClippedRuntimeMeanRat_le_integer_iff M source T K mean s).mp bound
  rw [sumPrefix_eq_original_word_sum] at h
  let billed : List Bool → Nat := fun w => originalOutcomeCost K
    (runTrailingSerialToReply M source (readAt w) T K 0 s)
  have eq : (fun w =>
      match runTrailingSerialToReply M source (readAt w) T K 0 s with
      | none => K
      | some out => out.2.length) = billed := by
    funext w
    unfold billed
    cases (runTrailingSerialToReply M source (readAt w) T K 0 s) with
    | none => rfl
    | some out => cases out <;> rfl
  have totals := congrArg
    (fun f : List Bool → Nat => ((words K).map f).sum) eq
  change ((words K).map billed).sum ≤ mean * 2^K
  exact Nat.le_trans (Nat.le_of_eq totals.symm) h

end TwoTapes.TrailingInput
