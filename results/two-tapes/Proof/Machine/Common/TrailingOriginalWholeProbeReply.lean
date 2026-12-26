module

public import TrailingOriginalAmbientIndexCore

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- If the original full bounded execution succeeds, its actual earlier
designated probe at the same fuel and on the same physical coins sees the
same genuine emitted whole reply. Silent rows are preserved. -/
theorem trailing_original_whole_probe_same_designated_reply
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable) (ordinal horizon fuel : Nat)
    {initial finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (inside : initial.work.header.ordinal ≤ ordinal ∧ ordinal < horizon)
    (original : runTrailingToReply M source coins horizon fuel initial = some (finish, rows)) :
    ∃ reply, trailingDesignatedObservedReply M source coins ordinal fuel initial = some reply ∧
      trailingAbsoluteReplyAt rows ordinal = some reply := by
  induction fuel generalizing initial finish rows with
  | zero =>
    have notHorizon := Nat.ne_of_lt (Nat.lt_of_le_of_lt inside.1 inside.2)
    simp [runTrailingToReply, notHorizon] at original
  | succ fuel ih =>
    have beforeHorizon := Nat.lt_of_le_of_lt inside.1 inside.2
    have notHorizon := Nat.ne_of_lt beforeHorizon
    have beforeProbe := Nat.lt_succ_of_le inside.1
    have notProbe := Nat.ne_of_lt beforeProbe
    cases actualStep : trailingStep M source coins initial with
    | none => simp [runTrailingToReply, notHorizon, beforeHorizon, actualStep] at original
    | some tick =>
      obtain ⟨next,report⟩ := tick
      cases actualTail : runTrailingToReply M source coins horizon fuel next with
      | none =>
        simp [runTrailingToReply, notHorizon, beforeHorizon, actualStep, actualTail] at original
      | some tail =>
        obtain ⟨terminal, tailRows⟩ := tail
        have same : some (terminal, report :: tailRows) = some (finish, rows) := by
          simpa [runTrailingToReply, notHorizon, beforeHorizon, actualStep, actualTail] using original
        have sameRows : report :: tailRows = rows := congrArg Prod.snd (Option.some.inj same)
        have clock := trailing_step_preserves_report_clock M source coins actualStep
        have old : report.ordinalBefore = initial.work.header.ordinal := clock.2.1
        have nextOrd : next.work.header.ordinal =
            initial.work.header.ordinal + (if report.reply.isSome then 1 else 0) := clock.2.2.1
        have prepend (last : TrailingState p Q Sym Cmd) (earlier : List (TrailingReport p Cmd Reply))
            (beforeProbeRun : runTrailingToReply M source coins (ordinal + 1) fuel next = some (last, earlier)) :
            runTrailingToReply M source coins (ordinal + 1) (fuel + 1) initial =
              some (last, report :: earlier) := by
          simp [runTrailingToReply, notProbe, beforeProbe, actualStep, beforeProbeRun]
        have useTail (still : next.work.header.ordinal ≤ ordinal)
            (headMiss : (if report.ordinalBefore = ordinal then report.reply else none) = none) :
            ∃ reply,
              trailingDesignatedObservedReply M source coins ordinal (fuel + 1) initial = some reply ∧
                trailingAbsoluteReplyAt rows ordinal = some reply := by
          obtain ⟨reply, earlier, whole⟩ := ih (initial := next) (finish := terminal)
            (rows := tailRows) ⟨still,inside.2⟩ actualTail
          cases earlyRun : runTrailingToReply M source coins (ordinal + 1) fuel next with
          | none => simp [trailingDesignatedObservedReply, earlyRun] at earlier
          | some prefixResult =>
            obtain ⟨mid, initialRows⟩ := prefixResult
            have beforePick : trailingAbsoluteReplyAt initialRows ordinal = some reply := by
              simpa only [trailingDesignatedObservedReply, earlyRun, Option.bind_some] using earlier
            refine ⟨reply, ?_, ?_⟩
            · rw [trailingDesignatedObservedReply, prepend mid initialRows earlyRun]
              simpa only [Option.bind_some, trailingAbsoluteReplyAt, List.findSome?_cons, headMiss] using beforePick
            · rw [← sameRows]
              simpa only [trailingAbsoluteReplyAt, List.findSome?_cons, headMiss] using whole
        by_cases isAt : report.ordinalBefore = ordinal
        · cases emitted : report.reply with
          | none =>
            have atNext : next.work.header.ordinal = ordinal := by
              rw [nextOrd, ← old, isAt]
              simp [emitted]
            exact useTail (Nat.le_of_eq atNext) (by simp [isAt, emitted])
          | some reply =>
            have atNext : next.work.header.ordinal = ordinal + 1 := by
              rw [nextOrd, ← old, isAt]
              simp [emitted]
            have stop : runTrailingToReply M source coins (ordinal + 1) fuel next = some (next, []) := by
              cases fuel <;> simp [runTrailingToReply, atNext]
            refine ⟨reply, ?_, ?_⟩
            · rw [trailingDesignatedObservedReply, prepend next [] stop]
              simp [trailingAbsoluteReplyAt, isAt, emitted]
            · rw [← sameRows]
              simp [trailingAbsoluteReplyAt, isAt, emitted]
        · have strict : initial.work.header.ordinal < ordinal := by
            apply Nat.lt_of_le_of_ne inside.1
            intro eq
            exact isAt (old.trans eq)
          have gain : (if report.reply.isSome then 1 else 0 : Nat) ≤ 1 := by
            cases emitted : report.reply <;> simp
          have still : next.work.header.ordinal ≤ ordinal := by
            calc
              _ = initial.work.header.ordinal + (if report.reply.isSome then 1 else 0) := nextOrd
              _ ≤ initial.work.header.ordinal + 1 := Nat.add_le_add_left gain _
              _ ≤ ordinal := Nat.succ_le_of_lt strict
          exact useTail still (by simp [isAt])

end TwoTapes.TrailingInput
