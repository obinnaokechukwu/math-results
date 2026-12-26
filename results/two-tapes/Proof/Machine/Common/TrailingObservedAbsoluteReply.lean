module

public import TrailingInputReportClock

@[expose] public section

/-! Genuine emitted tuples at old reply ordinals, not at tick indices. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- Ignore silent transitions even at the requested old ordinal. -/
def trailingAbsoluteReplyAt {p : Nat} {Cmd Reply : Type}
    (rows : List (TrailingReport p Cmd Reply)) (ordinal : Nat) : Option Reply :=
  rows.findSome? (fun report => if report.ordinalBefore = ordinal then report.reply else none)

/-- This lookup never invents an output or silently indexes a tick. -/
theorem trailing_absolute_reply_lookup_has_report {p : Nat} {Cmd Reply : Type}
    (rows : List (TrailingReport p Cmd Reply)) (ordinal : Nat) {reply : Reply}
    (lookup : trailingAbsoluteReplyAt rows ordinal = some reply) :
    ∃ report ∈ rows, report.ordinalBefore = ordinal ∧ report.reply = some reply := by
  have found : rows.findSome?
      (fun report => if report.ordinalBefore = ordinal then report.reply else none) = some reply :=
    lookup
  obtain ⟨report, member, eq⟩ := List.exists_of_findSome?_eq_some found
  by_cases atOrdinal : report.ordinalBefore = ordinal
  · exact ⟨report, member, atOrdinal, by simpa only [ite_eq_left atOrdinal] using eq⟩
  · simp [atOrdinal] at eq

/-- A real successful first-cut observation contains the designated
emission at each completed old reply ordinal in the interval. No
default reply is used to make a missing lookup succeed. -/
theorem actual_trailing_completed_ordinal_has_reply
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable) (cut fuel ordinal : Nat)
    {start finish : TrailingState p Q Sym Cmd} {rows : List (TrailingReport p Cmd Reply)}
    (chosen : start.work.header.ordinal ≤ ordinal ∧ ordinal < cut)
    (observation : runTrailingToReply M source coins cut fuel start = some (finish, rows)) :
    ∃ reply, trailingAbsoluteReplyAt rows ordinal = some reply := by
  induction fuel generalizing start finish rows with
  | zero =>
    have notCut := Nat.ne_of_lt (Nat.lt_of_le_of_lt chosen.1 chosen.2)
    simp [runTrailingToReply, notCut] at observation
  | succ fuel ih =>
    have beforeCut : start.work.header.ordinal < cut := Nat.lt_of_le_of_lt chosen.1 chosen.2
    have notCut := Nat.ne_of_lt beforeCut
    cases actualStep : trailingStep M source coins start with
    | none => simp [runTrailingToReply, notCut, beforeCut, actualStep] at observation
    | some tick =>
      obtain ⟨next, report⟩ := tick
      cases actualTail : runTrailingToReply M source coins cut fuel next with
      | none => simp [runTrailingToReply, notCut, beforeCut, actualStep, actualTail] at observation
      | some terminal =>
        obtain ⟨final, tail⟩ := terminal
        have outEq : some (final, report :: tail) = some (finish, rows) := by
          simpa [runTrailingToReply, notCut, beforeCut, actualStep, actualTail] using observation
        have rowsEq : report :: tail = rows := congrArg Prod.snd (Option.some.inj outEq)
        have clock := trailing_step_preserves_report_clock M source coins actualStep
        have old : report.ordinalBefore = start.work.header.ordinal := clock.2.1
        have newOrd : next.work.header.ordinal =
            start.work.header.ordinal + (if report.reply.isSome then 1 else 0) := clock.2.2.1
        have inTail (nextBefore : next.work.header.ordinal ≤ ordinal)
            (skipped : (if report.ordinalBefore = ordinal then report.reply else none) = none) :
            ∃ reply, trailingAbsoluteReplyAt rows ordinal = some reply := by
          obtain ⟨reply, found⟩ :=
            ih (start := next) (finish := final) (rows := tail) ⟨nextBefore, chosen.2⟩ actualTail
          refine ⟨reply, ?_⟩
          rw [← rowsEq]
          simpa only [trailingAbsoluteReplyAt, List.findSome?_cons, skipped] using found
        by_cases isOrdinal : report.ordinalBefore = ordinal
        · cases emitted : report.reply with
          | none =>
            have nextAt : next.work.header.ordinal = ordinal := by
              rw [newOrd, ← old, isOrdinal]
              simp [emitted]
            exact inTail (Nat.le_of_eq nextAt) (by simp [isOrdinal, emitted])
          | some reply =>
            refine ⟨reply, ?_⟩
            rw [← rowsEq]
            simp [trailingAbsoluteReplyAt, isOrdinal, emitted]
        · have strictlyEarlier : start.work.header.ordinal < ordinal := by
            apply Nat.lt_of_le_of_ne chosen.1
            intro same
            exact isOrdinal (old.trans same)
          have stepGain : (if report.reply.isSome then 1 else 0 : Nat) ≤ 1 := by
            cases emitted : report.reply <;> simp
          have nextBefore : next.work.header.ordinal ≤ ordinal := by
            calc
              _ = start.work.header.ordinal + (if report.reply.isSome then 1 else 0) := newOrd
              _ ≤ start.work.header.ordinal + 1 := Nat.add_le_add_left stepGain _
              _ ≤ _ := Nat.succ_le_of_lt strictlyEarlier
          exact inTail nextBefore (by simp [isOrdinal])

end TwoTapes.TrailingInput
