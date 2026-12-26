module

public import TrailingOriginalSerialFiniteCapacity
public import TrailingOriginalEarlyWrongMaskWordCensus
public import AdaptiveInitFiniteOutcomeListLaw

@[expose] public section

namespace TwoTapes.SerialFairPrefix

/-- Transport the correct-prefix count from the common cube to the upper
bound given by the available capacity after deleting the wrong prefixes. -/
theorem correct_count_le_complement_ratio (B A K L : Nat)
    (wrongFits : B ≤ 2 ^ K)
    (common :
      B * 2 ^ (max K L - K) + A * 2 ^ (max K L - L) ≤ 2 ^ max K L) :
    A * 2 ^ K ≤ (2 ^ K - B) * 2 ^ L := by
  let H := max K L
  let X : Nat := 2 ^ K
  let Y : Nat := 2 ^ L
  let U : Nat := 2 ^ (H-K)
  let V : Nat := 2 ^ (H-L)
  have inside : B ≤ X := wrongFits
  have hK : K ≤ H := Nat.le_max_left K L
  have hL : L ≤ H := Nat.le_max_right K L
  have fillK : K + (H-K) = H := by omega
  have fillL : L + (H-L) = H := by omega
  have countK : X * U = 2 ^ H := by
    dsimp only [X, U]
    rw [← Nat.pow_add, fillK]
  have countL : Y * V = 2 ^ H := by
    dsimp only [Y, V]
    rw [← Nat.pow_add, fillL]
  have divideX : B + (X-B) = X := by omega
  have partitionX : B * U + (X-B) * U = X * U := by
    rw [← Nat.add_mul, divideX]
  have cap : B * U + A * V ≤ B * U + (X-B) * U := by
    rw [partitionX, countK]
    exact common
  have credit : A * V ≤ (X-B) * U := Nat.le_of_add_le_add_left cap
  have scaled : (A * X) * V ≤ ((X-B) * Y) * V := calc
    (A * X) * V = (A * V) * X := by ac_rfl
    _ ≤ ((X-B) * U) * X := Nat.mul_le_mul_right X credit
    _ = (X-B) * (X * U) := by ac_rfl
    _ = (X-B) * (Y * V) := congrArg (fun z => (X-B) * z) (countK.trans countL.symm)
    _ = ((X-B) * Y) * V := (Nat.mul_assoc _ _ _).symm
  exact Nat.le_of_mul_le_mul_right scaled (Nat.pow_pos (by decide : 0 < 2))

/-- Comparing the original reciprocal success lower rate with the
correct-event upper capacity yields the finite wrong bound. -/
theorem complement_ratio_pays_wrong (B K G : Nat)
    (two : 2 ≤ G) (wrongFits : B ≤ 2 ^ K)
    (compare : (G + 2) * 2 ^ K ≤ (2 ^ K - B) * (2 * G)) :
    (2 * G) * B ≤ (G - 2) * 2 ^ K := by
  let X : Nat := 2 ^ K
  let R := X - B
  have inside : B ≤ X := wrongFits
  have splitX : R + B = X := Nat.sub_add_cancel inside
  have splitG : (G + 2) + (G - 2) = 2 * G := by omega
  have lower : (G + 2) * X ≤ R * (2 * G) := compare
  have paid : (G + 2) * X + (2 * G) * B ≤ (2 * G) * X := calc
    (G + 2) * X + (2 * G) * B ≤ R * (2 * G) + (2 * G) * B :=
      Nat.add_le_add_right lower _
    _ = (2 * G) * (R + B) := by
      rw [Nat.mul_add, Nat.mul_comm R (2 * G)]
    _ = (2 * G) * X := by rw [splitX]
  have expand : (2 * G) * X = (G + 2) * X + (G - 2) * X := by
    rw [← splitG, Nat.add_mul]
  rw [expand] at paid
  exact Nat.le_of_add_le_add_left paid

end TwoTapes.SerialFairPrefix

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.AdaptiveCube

/-- The literal whole designated reply, if observed at the original first
cut on this chronological finite word. Silence never counts as correct. -/
noncomputable def originalSerialCorrectAtCapBit
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d cap : Nat) (s : TrailingState p Q Sym Cmd) (truth : Reply) (w : List Bool) : Bool := by
  classical
  exact decide ((runTrailingSerialToReply M source (readAt w) (d + 1) cap 0 s).bind
    (fun result => trailingAbsoluteReplyAt result.2 d) = some truth)

/-- Literal spelling of the unique original correct-at-cap bit. -/
theorem trailing_original_serial_correct_cap_bit_eq_literal
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d cap : Nat) (s : TrailingState p Q Sym Cmd) (truth : Reply) (w : List Bool) :
    originalSerialCorrectAtCapBit M source d cap s truth w =
      @decide ((runTrailingSerialToReply M source (readAt w) (d + 1) cap 0 s).bind
        (fun result => trailingAbsoluteReplyAt result.2 d) = some truth)
        (Classical.propDecidable _) := by
  unfold originalSerialCorrectAtCapBit <;> exact decide_eq_decide.mpr Iff.rfl

/-- The exact fixed-input strict rational tests pay the finite original wrong
mask at every cap. Correct and wrong share the original source, state,
designated old ordinal, true tuple and chronological stream. Neither a
finite attaining cap of the limiting success rate nor a probability law
is assumed. -/
theorem trailing_original_serial_wrong_mask_rate_of_correct_tests
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d K : Nat) (s : TrailingState p Q Sym Cmd) (truth : Reply) (G : Nat)
    (two : 2 ≤ G)
    (correctTests : ∀ (testNum testDen : Nat), 0 < testDen →
      testNum * (2 * G) < (G + 2) * testDen →
      ∃ L : Nat, testNum * 2 ^ L <
        countOn (originalSerialCorrectAtCapBit M source d L s truth) (words L) * testDen) :
    (2 * G) * FairPrefixMasks.count (trailingOriginalEarlyWrongMask M source d K s truth) ≤
      (G - 2) * 2 ^ K := by
  let wrong : List Bool → Bool := fun w =>
    originalEarlyWrongBit d truth
      (runTrailingSerialToReply M source (readAt w) (d + 1) K 0 s)
  let B := countOn wrong (words K)
  have wordsLength (n : Nat) : (words n).length = 2 ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [words, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]
  have fits : B ≤ 2 ^ K := by
    rw [← wordsLength K]
    change ((words K).filter wrong).length ≤ (words K).length
    apply List.length_filter_le
  have compare : (G + 2) * 2 ^ K ≤ (2 ^ K - B) * (2 * G) := by
    apply Nat.le_of_not_gt
    intro strict
    obtain ⟨L, observed⟩ := correctTests (2 ^ K - B) (2 ^ K)
      (Nat.pow_pos (by decide : 0 < 2)) strict
    let good : List Bool → Bool := fun w =>
      @decide ((runTrailingSerialToReply M source (readAt w) (d + 1) L 0 s).bind
        (fun result => trailingAbsoluteReplyAt result.2 d) = some truth)
        (Classical.propDecidable _)
    have actual : good = originalSerialCorrectAtCapBit M source d L s truth := by
      funext w
      exact (trailing_original_serial_correct_cap_bit_eq_literal M source d L s truth w).symm
    have cap : B * 2 ^ (max K L - K) +
        countOn good (words L) * 2 ^ (max K L - L) ≤ 2 ^ max K L :=
      trailing_original_serial_fixed_cut_wrong_correct_capacity M source d K L s truth
    rw [actual] at cap
    have reserved :=
      TwoTapes.SerialFairPrefix.correct_count_le_complement_ratio B
        (countOn (originalSerialCorrectAtCapBit M source d L s truth) (words L))
        K L fits cap
    exact (Nat.not_lt_of_ge reserved) observed
  have paid := TwoTapes.SerialFairPrefix.complement_ratio_pays_wrong B K G two fits compare
  rw [trailing_original_early_wrong_mask_word_census]
  exact paid

end TwoTapes.TrailingInput
