module

public import TrailingOriginalEarlyWrongBitCore
public import TrailingSerialAbsoluteWindowHorizon
public import AdaptiveInitCubeMaskSemantics
public import AdaptiveInitFiniteOutcomeListLaw

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.AdaptiveCube

/-- The two literal fixed-input designated outcomes, under their own fuel
bounds, occupy disjoint portions of the common chronological Boolean cube. -/
theorem trailing_original_serial_fixed_cut_wrong_correct_capacity
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d K L : Nat) (s : TrailingState p Q Sym Cmd) (truth : Reply) :
    let H := max K L
    let wrong : List Bool → Bool := fun w =>
      originalEarlyWrongBit d truth
        (runTrailingSerialToReply M source (readAt w) (d + 1) K 0 s)
    let good : List Bool → Bool := fun w =>
      @decide
        ((runTrailingSerialToReply M source (readAt w) (d + 1) L 0 s).bind
          (fun result => trailingAbsoluteReplyAt result.2 d) = some truth)
        (Classical.propDecidable _)
    countOn wrong (words K) * 2 ^ (H - K) +
      countOn good (words L) * 2 ^ (H - L) ≤ 2 ^ H := by
  let H := max K L
  let wrong : List Bool → Bool := fun w =>
    originalEarlyWrongBit d truth
      (runTrailingSerialToReply M source (readAt w) (d + 1) K 0 s)
  let good : List Bool → Bool := fun w =>
    @decide
      ((runTrailingSerialToReply M source (readAt w) (d + 1) L 0 s).bind
        (fun result => trailingAbsoluteReplyAt result.2 d) = some truth)
      (Classical.propDecidable _)
  change countOn wrong (words K) * 2 ^ (H - K) +
    countOn good (words L) * 2 ^ (H - L) ≤ 2 ^ H
  have wordsLength (n : Nat) : (words n).length = 2 ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [words, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]
  have countHeads (pick : List Bool → Bool) (n : Nat) :
      countOn pick (words (n+1)) =
        countOn (fun w => pick (false :: w)) (words n) +
        countOn (fun w => pick (true :: w)) (words n) := by
    simp [countOn, words, List.filter_map, Function.comp_def]
  have prefixCopies (pick : List Bool → Bool) (n extra : Nat) :
      countOn (fun w => pick (w.take n)) (words (n+extra)) =
        countOn pick (words n) * 2 ^ extra := by
    induction n generalizing pick with
    | zero =>
      cases empty : pick [] <;> simp [countOn, words, empty]
      have all : (words extra).filter (fun _ => true) = words extra := by
        generalize words extra = ws
        induction ws with
        | nil => rfl
        | cons a l ih => simp [ih]
      rw [all]
      exact wordsLength extra
    | succ n ih =>
      have adjust : n+1+extra = n+extra+1 := by omega
      rw [adjust, countHeads, countHeads]
      simp only [List.take_succ_cons]
      rw [ih (fun w => pick (false :: w)), ih (fun w => pick (true :: w)), Nat.add_mul]
  have readTake (w : List Bool) (n k : Nat) (inside : k < n) :
      readAt (w.take n) k = readAt w k := by
    induction n generalizing w k with
    | zero => omega
    | succ n ih =>
      cases w with
      | nil => simp [readAt]
      | cons a w =>
        cases k with
        | zero => rfl
        | succ k => exact ih w k (Nat.lt_of_succ_lt_succ inside)
  have sameBelow (n : Nat) (w : List Bool) :
      runTrailingSerialToReply M source (readAt (w.take n)) (d + 1) n 0 s =
        runTrailingSerialToReply M source (readAt w) (d + 1) n 0 s := by
    have agrees : ∀ i, 0 ≤ i → i < 0 + n → readAt (w.take n) i = readAt w i := by
      intro i _ before
      exact readTake w n i (by simpa only [Nat.zero_add] using before)
    cases a : runTrailingSerialToReply M source (readAt (w.take n)) (d + 1) n 0 s with
    | some out =>
        exact (trailing_serial_fixed_cut_absolute_window_completion M source
          (readAt (w.take n)) (readAt w) (d + 1) n n 0 s out
          (Nat.le_refl _) agrees a).symm
    | none =>
        cases b : runTrailingSerialToReply M source (readAt w) (d + 1) n 0 s with
        | none => rfl
        | some out =>
            have recovered := trailing_serial_fixed_cut_absolute_window_completion M source
              (readAt w) (readAt (w.take n)) (d + 1) n n 0 s out
              (Nat.le_refl _) (fun i lo hi => (agrees i lo hi).symm) b
            rw [a] at recovered
            cases recovered
  have wrongExcludes (machine : TrailingMachine p Q Cmd Sym Reply)
      (src : CommandSchedule Cmd) (bits : Nat → Bool) (cut small large : Nat)
      (start : TrailingState p Q Sym Cmd) (wanted : Reply)
      (bad : originalEarlyWrongBit cut wanted
        (runTrailingSerialToReply machine src bits (cut + 1) small 0 start) = true)
      (correct : (runTrailingSerialToReply machine src bits (cut + 1) large 0 start).bind
        (fun out => trailingAbsoluteReplyAt out.2 cut) = some wanted) : False := by
    have reported : ∃ answer, (runTrailingSerialToReply machine src bits (cut + 1) small 0
        start).bind (fun out => trailingAbsoluteReplyAt out.2 cut) =
        some answer ∧ answer ≠ wanted := by
      simpa only [originalEarlyWrongBit, decide_eq_true_eq] using bad
    obtain ⟨answer, seen, different⟩ := reported
    cases lo : runTrailingSerialToReply machine src bits (cut + 1) small 0 start with
    | none =>
        rw [lo] at seen
        change (none : Option Reply) = some answer at seen
        cases seen
    | some earlier =>
        rw [lo] at seen
        change trailingAbsoluteReplyAt earlier.2 cut = some answer at seen
        cases hi : runTrailingSerialToReply machine src bits (cut + 1) large 0 start with
        | none =>
            rw [hi] at correct
            change (none : Option Reply) = some wanted at correct
            cases correct
        | some later =>
            rw [hi] at correct
            change trailingAbsoluteReplyAt later.2 cut = some wanted at correct
            have first := trailing_serial_fixed_cut_absolute_window_completion machine src bits
              bits (cut + 1) small (max small large) 0 start earlier
              (Nat.le_max_left _ _) (fun _ _ _ => rfl) lo
            have second := trailing_serial_fixed_cut_absolute_window_completion machine src bits
              bits (cut + 1) large (max small large) 0 start later
              (Nat.le_max_right _ _) (fun _ _ _ => rfl) hi
            have equal : earlier = later := Option.some.inj (first.symm.trans second)
            rw [equal] at seen
            exact different (Option.some.inj (seen.symm.trans correct))
  have kLe : K ≤ H := Nat.le_max_left K L
  have lLe : L ≤ H := Nat.le_max_right K L
  have kFill : K + (H-K) = H := by omega
  have lFill : L + (H-L) = H := by omega
  have liftWrong :
      countOn (fun w => wrong (w.take K)) (words H) =
        countOn wrong (words K) * 2 ^ (H-K) := by
    have copied := prefixCopies wrong K (H-K)
    rw [kFill] at copied
    exact copied
  have liftGood :
      countOn (fun w => good (w.take L)) (words H) =
        countOn good (words L) * 2 ^ (H-L) := by
    have copied := prefixCopies good L (H-L)
    rw [lFill] at copied
    exact copied
  have exclusive : ∀ w ∈ words H, wrong (w.take K) = true → good (w.take L) = false := by
    intro w _ hWrong
    cases hGood : good (w.take L) with
    | false => rfl
    | true =>
      have wrongWhole : originalEarlyWrongBit d truth
          (runTrailingSerialToReply M source (readAt w) (d + 1) K 0 s) = true := by
        simpa only [wrong, sameBelow K w] using hWrong
      have goodPrefix :
          (runTrailingSerialToReply M source (readAt (w.take L)) (d + 1) L 0 s).bind
            (fun result => trailingAbsoluteReplyAt result.2 d) = some truth := by
        simpa only [good, decide_eq_true_eq] using hGood
      rw [sameBelow L w] at goodPrefix
      exact False.elim
        (wrongExcludes M source (readAt w)
          d K L s truth wrongWhole goodPrefix)
  calc
    countOn wrong (words K) * 2 ^ (H-K) + countOn good (words L) * 2 ^ (H-L) =
        countOn (fun w => wrong (w.take K)) (words H) +
          countOn (fun w => good (w.take L)) (words H) := by
      rw [liftWrong, liftGood]
    _ = countOn (fun w => wrong (w.take K) || good (w.take L)) (words H) :=
      (countOn_or_disjoint (fun w => wrong (w.take K)) (fun w => good (w.take L))
        (words H) exclusive).symm
    _ ≤ (words H).length := by
      unfold countOn
      apply List.length_filter_le
    _ = 2 ^ H := wordsLength H

end TwoTapes.TrailingInput
