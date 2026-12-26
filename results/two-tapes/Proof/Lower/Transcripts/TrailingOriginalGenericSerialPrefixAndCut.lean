module

public import TrailingAttemptSerial
public import TrailingInputReportClock

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- Literal serial coin stream, same physical initial state, and no
consultation beyond the current report: extending the input word
does not change any cut before the common prefix. -/
theorem original_trailing_serial_input_prefix_eq
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply)
    (left right : CommandSchedule Cmd) (stream : Nat → Bool)
    (cut fuel offset : Nat) (initial : TrailingState p Q Sym Cmd)
    (samePrefix : ∀ j : Nat, j < cut → left j = right j) :
    runTrailingSerialToReply M left stream cut fuel offset initial =
      runTrailingSerialToReply M right stream cut fuel offset initial := by
  have consultEq (s : TrailingState p Q Sym Cmd) (inside : s.work.header.ordinal < cut) :
      checkedConsult left s.cursor s.work.header.ordinal =
        checkedConsult right s.cursor s.work.header.ordinal := by
    by_cases legal : s.cursor ≤ s.work.header.ordinal
    · simp only [checkedConsult, ite_eq_left legal,
        samePrefix s.cursor (Nat.lt_of_le_of_lt legal inside)]
    · simp only [checkedConsult, ite_eq_right legal]
  have askEq (s : TrailingState p Q Sym Cmd) (inside : s.work.header.ordinal < cut) :
      trailingAttemptsCoin M left s = trailingAttemptsCoin M right s := by
    simp only [trailingAttemptsCoin, consultEq s inside]
  have stepEq (s : TrailingState p Q Sym Cmd) (inside : s.work.header.ordinal < cut)
      (b : Bool) : trailingStep M left (fun _ _ => b) s = trailingStep M right (fun _ _ => b) s := by
    have sampleEq (xs : Fin p → Sym) :
        collectTrailingSample M left (fun _ _ => b) s xs =
          collectTrailingSample M right (fun _ _ => b) s xs := by
      simp [collectTrailingSample, consultEq s inside]
    cases workRead : scannedSymbols s.work with
    | none => simp [trailingStep, workRead]
    | some xs => simp [trailingStep, workRead, sampleEq xs]
  induction fuel generalizing offset initial with
  | zero => rfl
  | succ fuel ih =>
      by_cases hit : initial.work.header.ordinal = cut
      · simp [runTrailingSerialToReply, hit]
      · by_cases inside : initial.work.header.ordinal < cut
        · rw [runTrailingSerialToReply, runTrailingSerialToReply,
            ite_eq_right hit, ite_eq_right hit, ite_eq_left inside, ite_eq_left inside,
            askEq initial inside]
          dsimp only
          rw [stepEq initial inside]
          cases step : trailingStep M right
            (fun _ _ => if trailingAttemptsCoin M right initial then stream offset else false) initial with
          | none => rfl
          | some out =>
              rcases out with ⟨next,report⟩
              exact congrArg (Option.map (fun x : TrailingState p Q Sym Cmd ×
                List (TrailingReport p Cmd Reply) => (x.1, report :: x.2)))
                (ih (if trailingAttemptsCoin M right initial then offset+1 else offset) next)
        · simp [runTrailingSerialToReply, hit, inside]

/-- Successful later literal serial cut implies a successful earlier
cut with exactly the same original stream and fuel. No independently
successful run is supplied. -/
theorem original_trailing_serial_cut_success_mono
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply)
    (source : CommandSchedule Cmd) (stream : Nat → Bool)
    (early late fuel offset : Nat) (s : TrailingState p Q Sym Cmd)
    (start : s.work.header.ordinal ≤ early) (ordered : early ≤ late)
    (done : runTrailingSerialToReply M source stream late fuel offset s ≠ none) :
    runTrailingSerialToReply M source stream early fuel offset s ≠ none := by
  induction fuel generalizing offset s with
  | zero =>
      by_cases atLate : s.work.header.ordinal = late
      · have atEarly : s.work.header.ordinal = early :=
          Nat.le_antisymm start (Nat.le_trans ordered (Nat.le_of_eq atLate.symm))
        simp [runTrailingSerialToReply, atEarly]
      · exact False.elim (done (by simp [runTrailingSerialToReply, atLate]))
  | succ fuel ih =>
      by_cases atEarly : s.work.header.ordinal = early
      · simp [runTrailingSerialToReply, atEarly]
      · have beforeEarly : s.work.header.ordinal < early := Nat.lt_of_le_of_ne start atEarly
        have beforeLate : s.work.header.ordinal < late := Nat.lt_of_lt_of_le beforeEarly ordered
        have notLate : s.work.header.ordinal ≠ late := Nat.ne_of_lt beforeLate
        let ask := trailingAttemptsCoin M source s
        let bit := if ask then stream offset else false
        let nextOffset := if ask then offset+1 else offset
        have unroll (target : Nat) (notAt : s.work.header.ordinal ≠ target)
            (before : s.work.header.ordinal < target) :
            runTrailingSerialToReply M source stream target (fuel+1) offset s =
              (match trailingStep M source (fun _ _ => bit) s with
              | none => none
              | some (u, report) =>
                  (runTrailingSerialToReply M source stream target fuel nextOffset u).map
                    (fun (finish,rs) => (finish,report::rs))) := by
          rw [runTrailingSerialToReply, ite_eq_right notAt, ite_eq_left before] <;> rfl
        rw [unroll late notLate beforeLate] at done
        cases actual : trailingStep M source (fun _ _ => bit) s with
        | none =>
            exact False.elim (done (by rw [actual]))
        | some out =>
            rcases out with ⟨next,report⟩
            have clock := trailing_step_preserves_report_clock M source (fun _ _ => bit) actual
            have atMostOne : (if report.reply.isSome then 1 else 0 : Nat) ≤ 1 := by
              cases report.reply <;> simp
            have nextFits : next.work.header.ordinal ≤ early := by
              calc
                _ = s.work.header.ordinal + (if report.reply.isSome then 1 else 0) := clock.2.2.1
                _ ≤ s.work.header.ordinal + 1 := Nat.add_le_add_left atMostOne _
                _ ≤ _ := Nat.succ_le_of_lt beforeEarly
            have tailDone : runTrailingSerialToReply M source stream late fuel
                nextOffset next ≠ none := by
              intro absent
              exact done (by simp only [actual, absent, Option.map_none])
            have earlyDone := ih nextOffset next nextFits tailDone
            cases reached : runTrailingSerialToReply M source stream early fuel
                nextOffset next with
            | none => exact False.elim (earlyDone reached)
            | some result =>
                rw [unroll early atEarly beforeEarly, actual]
                change (runTrailingSerialToReply M source stream early fuel nextOffset next).map
                  (fun z => (z.1, report :: z.2)) ≠ none
                rw [reached]
                exact Option.some_ne_none _

end TwoTapes.TrailingInput
