module

public import TrailingOriginalOrdinaryStandardFairFiniteTail
public import TrailingSerialPureFairTailExpectation
public import TrailingSerialTailCharge
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory FairPrefixMasks FairRationalCut TwoTapes.StagedDecoder

/-- The least actual successful serial fuel, with infinity on
noncompletion, in the unchanged Appendix B trailing controller. -/
noncomputable def originalTrailingExtendedSerialWork
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset : Nat) (s : TrailingState p Q Sym Cmd) (x : Nat → Bool) : ℝ≥0∞ := by
  classical
  exact if done : ∃ k, runTrailingSerialToReply M source x cut k offset s ≠ none
    then (Nat.find done : ℝ≥0∞) else ⊤

private theorem original_trailing_serial_success_mono
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset : Nat) (s : TrailingState p Q Sym Cmd) (x : Nat → Bool)
    (k l : Nat) (h : k ≤ l)
    (done : runTrailingSerialToReply M source x cut k offset s ≠ none) :
    runTrailingSerialToReply M source x cut l offset s ≠ none := by
  cases eq : runTrailingSerialToReply M source x cut k offset s with
  | none => exact False.elim (done eq)
  | some out =>
      have ext := trailing_serial_fixed_cut_absolute_window_completion M source x x
        cut k l offset s out h (fun _ _ _ => rfl) eq
      rw [ext]
      exact Option.some_ne_none _

/-- Literal timeout is equivalent to exceeding that true least fuel. -/
theorem original_trailing_extended_serial_timeout_iff
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset : Nat) (s : TrailingState p Q Sym Cmd) (j : Nat) (x : Nat → Bool) :
    pureSerialTimeoutEvent M source cut offset s j x ↔
      (j : ℝ≥0∞) < originalTrailingExtendedSerialWork M source cut offset s x := by
  classical
  have timeout : pureSerialTimeoutEvent M source cut offset s j x ↔
      runTrailingSerialToReply M source x cut j offset s = none := by
    unfold pureSerialTimeoutEvent serialTimeoutFlag
    cases runTrailingSerialToReply M source x cut j offset s <;> simp
  rw [timeout]
  unfold originalTrailingExtendedSerialWork
  by_cases done : ∃ k, runTrailingSerialToReply M source x cut k offset s ≠ none
  · rw [dite_eq_left done]
    constructor
    · intro no
      have h : j < Nat.find done := by
        apply Nat.lt_of_not_ge
        intro le
        exact (original_trailing_serial_success_mono M source cut offset s x
          (Nat.find done) j le (Nat.find_spec done)) no
      exact Nat.cast_lt.mpr h
    · intro h
      by_contra no
      exact (Nat.not_lt.mpr (Nat.find_min' done no)) (Nat.cast_lt.mp h)
  · rw [dite_eq_right done]
    exact ⟨fun _ => ENNReal.natCast_lt_top j, fun _ => by
      by_contra no
      exact done ⟨j,no⟩⟩

/-- One successful completed physical run has this exact extended
charge: the number of recorded work transitions, not the fuel cap or
the number of output reports. -/
theorem original_trailing_extended_serial_work_eq_rows
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset K : Nat) (s : TrailingState p Q Sym Cmd) (x : Nat → Bool)
    (out : TrailingState p Q Sym Cmd × List (TrailingReport p Cmd Reply))
    (seen : runTrailingSerialToReply M source x cut K offset s = some out) :
    originalTrailingExtendedSerialWork M source cut offset s x = (out.2.length : ℝ≥0∞) := by
  classical
  have success : runTrailingSerialToReply M source x cut K offset s ≠ none := by
    rw [seen]
    exact Option.some_ne_none _
  have done : ∃ k, runTrailingSerialToReply M source x cut k offset s ≠ none := ⟨K,success⟩
  have exactAt := (trailing_serial_completion_exact_cost M source x cut K offset s out seen).2
  have byLength : runTrailingSerialToReply M source x cut out.2.length offset s ≠ none := by
    rw [exactAt]
    exact Option.some_ne_none _
  have minLe : Nat.find done ≤ out.2.length := Nat.find_min' done byLength
  have minCap : Nat.find done ≤ K := Nat.find_min' done success
  have minSuccess := Nat.find_spec done
  cases first : runTrailingSerialToReply M source x cut (Nat.find done) offset s with
  | none => exact False.elim (minSuccess first)
  | some firstOut =>
      have later := trailing_serial_fixed_cut_absolute_window_completion M source x x
        cut (Nat.find done) K offset s firstOut minCap (fun _ _ _ => rfl) first
      have same : firstOut = out := Option.some.inj (later.symm.trans seen)
      have lenLe := (trailing_serial_completion_exact_cost M source x cut
        (Nat.find done) offset s firstOut first).1
      rw [same] at lenLe
      unfold originalTrailingExtendedSerialWork
      rw [dite_eq_left done, Nat.le_antisymm minLe lenLe]

/-- Failure to finish the requested actual cut has cost infinity. -/
theorem original_trailing_extended_serial_work_eq_top_iff
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset : Nat) (s : TrailingState p Q Sym Cmd) (x : Nat → Bool) :
    originalTrailingExtendedSerialWork M source cut offset s x = ⊤ ↔
      ∀ k, runTrailingSerialToReply M source x cut k offset s = none := by
  classical
  unfold originalTrailingExtendedSerialWork
  by_cases done : ∃ k, runTrailingSerialToReply M source x cut k offset s ≠ none
  · rw [dite_eq_left done]
    exact ⟨fun h => False.elim (ENNReal.natCast_ne_top _ h),
      fun never => False.elim ((Nat.find_spec done) (never _))⟩
  · rw [dite_eq_right done]
    exact ⟨fun _ k => by by_contra denied; exact done ⟨k,denied⟩,fun _ => rfl⟩

/-- The checked original finite-mask tail argument now applies to
actual literal broader trailing serial work, on the same source. -/
theorem original_trailing_standard_serial_work_tail_lower
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset : Nat) (s : TrailingState p Q Sym Cmd) (q : Rat)
    (nonneg : 0 ≤ q)
    (paid : (cutSeries (fun j => rationalMaskOuterCost
      (pureSerialTimeoutEvent M source cut offset s j))).lower q) :
    originalOrdinaryFairRationalValue q <
      MeasureTheory.lintegral originalOrdinaryStandardFair
        (originalTrailingExtendedSerialWork M source cut offset s) := by
  let P := pureSerialTimeoutEvent M source cut offset s
  let mask (j : Nat) := tabulatePrefix (offset+j)
    (serialTimeoutFlag M source cut offset s j)
  refine original_ordinary_standard_finite_mask_tail_lower
    (fun j => offset+j) mask P ?_ _ ?_ q nonneg paid
  · intro j x
    rw [show P j = maskEventPred (mask j) from
      pureSerialTimeoutEvent_mask M source cut offset s j (offset+j) (Nat.le_refl _)]
  · intro j x hit
    have before := (original_trailing_extended_serial_timeout_iff
      M source cut offset s j x).mp hit
    unfold originalTrailingExtendedSerialWork at before ⊢
    by_cases done : ∃ k, runTrailingSerialToReply M source x cut k offset s ≠ none
    · rw [dite_eq_left done] at before ⊢
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp before))
    · rw [dite_eq_right done]
      exact le_top

end TwoTapes.TrailingInput
