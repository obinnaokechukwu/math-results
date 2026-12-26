module

public import TrailingOriginalPaperSerialReplyClock
public import TrailingSerialLiteralAbsoluteReplyWindow

@[expose] public section

/-! Literal truncation of the actual serial runner at an earlier
reply count. The same state, stream offset, and actual old rows are
retained, with no new fuel or rereading. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- A successful actual serial run splits exactly at a smaller
reply cut. Running with the earlier cutoff and the same fuel and
stream offset gives a literal prefix of the successful rows. -/
theorem trailing_original_serial_cut_is_whole_prefix
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (stream : Nat → Bool) (inner outer fuel offset : Nat)
    {start finish : TrailingState p Q Sym Cmd} {rows : List (TrailingReport p Cmd Reply)}
    (inside : start.work.header.ordinal ≤ inner ∧ inner ≤ outer)
    (actual : runTrailingSerialToReply M source stream outer fuel offset start = some (finish,rows)) :
    ∃ (middle : TrailingState p Q Sym Cmd) (earlier later : List (TrailingReport p Cmd Reply)),
      runTrailingSerialToReply M source stream inner fuel offset start = some (middle,earlier) ∧
        rows = earlier ++ later := by
  have atCut {s : TrailingState p Q Sym Cmd} {f j : Nat} (hit : s.work.header.ordinal = inner) :
      runTrailingSerialToReply M source stream inner f j s = some (s, []) := by
    cases f <;> rw [runTrailingSerialToReply, ite_eq_left hit]
  induction fuel generalizing offset start finish rows with
  | zero =>
      by_cases hit : start.work.header.ordinal = inner
      · exact ⟨start,[],rows,atCut hit,(List.nil_append _).symm⟩
      · have before : start.work.header.ordinal < outer :=
          Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne inside.1 hit) inside.2
        simp [runTrailingSerialToReply, Nat.ne_of_lt before] at actual
  | succ fuel ih =>
      by_cases hit : start.work.header.ordinal = inner
      · exact ⟨start,[],rows,atCut hit,(List.nil_append _).symm⟩
      · have before : start.work.header.ordinal < inner := Nat.lt_of_le_of_ne inside.1 hit
        have beforeOuter : start.work.header.ordinal < outer := Nat.lt_of_lt_of_le before inside.2
        simp only [runTrailingSerialToReply, ite_eq_right (Nat.ne_of_lt beforeOuter),
          ite_eq_left beforeOuter] at actual
        generalize one : trailingStep M source
          (fun _ _ => if trailingAttemptsCoin M source start = true then stream offset else false)
          start = moved at actual
        cases moved with
        | none => cases actual
        | some step =>
            obtain ⟨next,row⟩ := step
            let nextCoin := if trailingAttemptsCoin M source start = true then offset+1 else offset
            change (runTrailingSerialToReply M source stream outer fuel nextCoin next).map
                (fun out => (out.1,row :: out.2)) = some (finish,rows) at actual
            generalize rest : runTrailingSerialToReply M source stream outer fuel nextCoin next =
              residual at actual
            cases residual with
            | none => cases actual
            | some tailOut =>
                obtain ⟨ended,tailRows⟩ := tailOut
                have actualCons : some (ended,row :: tailRows) = some (finish,rows) := actual
                have eqRows : row :: tailRows = rows := congrArg Prod.snd (Option.some.inj actualCons)
                subst rows
                have clock := trailing_step_preserves_report_clock M source
                  (fun _ _ => if trailingAttemptsCoin M source start = true then stream offset else false) one
                have gain : (if row.reply.isSome then 1 else 0 : Nat) ≤ 1 := by
                  split <;> omega
                have advance := clock.2.2.1
                have still : next.work.header.ordinal ≤ inner := by omega
                obtain ⟨middle,earlier,later,short,joinTail⟩ :=
                  ih (offset := nextCoin) ⟨still,inside.2⟩ rest
                have follow :
                    runTrailingSerialToReply M source stream inner (fuel+1) offset start =
                      (runTrailingSerialToReply M source stream inner fuel nextCoin next).map
                        (fun out => (out.1,row :: out.2)) := by
                  simp only [runTrailingSerialToReply, ite_eq_right hit, ite_eq_left before, one, nextCoin]
                have shortCons : runTrailingSerialToReply M source stream inner (fuel+1) offset start =
                    some (middle,row :: earlier) := by
                  simpa only [short, Option.map_some] using follow
                exact ⟨middle,row :: earlier,later,shortCons,
                  by simpa only [List.cons_append] using congrArg (List.cons row) joinTail⟩

/-- The exact chronological designated probe and the actual complete
same-source serial trace see the same emitted reply at this old ordinal. -/
theorem trailing_original_serial_whole_probe_same_designated_reply
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (stream : Nat → Bool) (ordinal horizon fuel : Nat)
    {start finish : TrailingState p Q Sym Cmd} {rows : List (TrailingReport p Cmd Reply)}
    (inside : start.work.header.ordinal ≤ ordinal ∧ ordinal < horizon)
    (actual : runTrailingSerialToReply M source stream horizon fuel 0 start = some (finish,rows)) :
    ∃ reply, trailingSerialLiteralAbsoluteReplyAtCap M source stream ordinal fuel start = some reply ∧
      trailingAbsoluteReplyAt rows ordinal = some reply := by
  obtain ⟨middle,earlier,later,short,joined⟩ :=
    trailing_original_serial_cut_is_whole_prefix M source stream (ordinal+1) horizon fuel 0
      ⟨Nat.le_trans inside.1 (Nat.le_succ _), Nat.succ_le_of_lt inside.2⟩ actual
  have clock := original_paper_serial_actual_reply_clock M source stream (ordinal+1) fuel 0 short
  obtain ⟨reply,seen⟩ := clock.complete ordinal inside.1 (Nat.lt_succ_self _)
  have larger : trailingAbsoluteReplyAt rows ordinal = some reply := by
    rw [joined]
    unfold trailingAbsoluteReplyAt at seen ⊢
    simp [List.findSome?_append, seen]
  refine ⟨reply,?_,larger⟩
  unfold trailingSerialLiteralAbsoluteReplyAtCap
  exact Option.bind_eq_some_iff.mpr ⟨(middle,earlier),short,seen⟩

end TwoTapes.TrailingInput
