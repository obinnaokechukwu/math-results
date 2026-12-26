module

public import TrailingAttemptSerial
public import TrailingObservedAbsoluteReply

@[expose] public section

/-! The actual chronological runner's old-ordinal reply clock. This
does not change selection, count silent steps as replies, or turn a
missing observation into an answer. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

structure OriginalPaperSerialReplyClock {p : Nat} {Cmd Reply : Type}
    (start cut : Nat) (rows : List (TrailingReport p Cmd Reply)) : Prop where
  bounds : ∀ row ∈ rows, start ≤ row.ordinalBefore ∧ row.ordinalBefore < cut
  selector : ∀ row ∈ rows, ∀ y, row.reply = some y →
    trailingAbsoluteReplyAt rows row.ordinalBefore = some y
  complete : ∀ j, start ≤ j → j < cut → ∃ y, trailingAbsoluteReplyAt rows j = some y

private theorem paper_port_empty_reply_clock {p : Nat} {Cmd Reply : Type}
    {start cut : Nat} (hit : start = cut) :
    @OriginalPaperSerialReplyClock p Cmd Reply start cut [] := by
  constructor
  · intro row member
    cases member
  · intro row member
    cases member
  · intro j above below
    omega

private theorem paper_port_prepend_reply_clock {p : Nat} {Cmd Reply : Type}
    {start next cut : Nat} {row : TrailingReport p Cmd Reply}
    {tail : List (TrailingReport p Cmd Reply)}
    (old : row.ordinalBefore = start)
    (advance : next = start + (if row.reply.isSome then 1 else 0))
    (before : start < cut) (later : OriginalPaperSerialReplyClock next cut tail) :
    OriginalPaperSerialReplyClock start cut (row :: tail) := by
  have forward : start ≤ next := by omega
  have stepGain : (if row.reply.isSome then 1 else 0 : Nat) ≤ 1 := by
    cases emitted : row.reply <;> simp
  have stride : next ≤ start+1 := by omega
  have skipAt (j : Nat) (skipped : (if row.ordinalBefore = j then row.reply else none) = none) :
      trailingAbsoluteReplyAt (row :: tail) j = trailingAbsoluteReplyAt tail j := by
    simp only [trailingAbsoluteReplyAt, List.findSome?_cons, skipped]
  have yieldAt (j : Nat) (y : Reply)
      (selected : (if row.ordinalBefore = j then row.reply else none) = some y) :
      trailingAbsoluteReplyAt (row :: tail) j = some y := by
    simp only [trailingAbsoluteReplyAt, List.findSome?_cons, selected]
  constructor
  · intro actual member
    rcases List.mem_cons.mp member with here | there
    · subst actual
      rw [old]
      exact ⟨Nat.le_refl _, before⟩
    · have h := later.bounds actual there
      exact ⟨Nat.le_trans forward h.1, h.2⟩
  · intro actual member y says
    rcases List.mem_cons.mp member with here | there
    · subst actual
      exact yieldAt row.ordinalBefore y (by rw [ite_eq_left rfl]; exact says)
    · have h := later.selector actual there y says
      by_cases same : row.ordinalBefore = actual.ordinalBefore
      · cases emitted : row.reply with
        | none =>
            exact (skipAt actual.ordinalBefore (by simp only [ite_eq_left same, emitted])).trans h
        | some out =>
            have tall : next = start+1 := by simpa [emitted] using advance
            have lower := (later.bounds actual there).1
            omega
      · exact (skipAt actual.ordinalBefore (ite_eq_right same)).trans h
  · intro j above below
    by_cases atRow : row.ordinalBefore = j
    · cases emitted : row.reply with
      | some y =>
          exact ⟨y, yieldAt j y (by simpa only [ite_eq_left atRow] using emitted)⟩
      | none =>
          have stationary : next = start := by simpa [emitted] using advance
          obtain ⟨y, seen⟩ := later.complete j (by omega) below
          exact ⟨y, (skipAt j (by simp only [ite_eq_left atRow, emitted])).trans seen⟩
    · have nextBefore : next ≤ j := by omega
      obtain ⟨y, seen⟩ := later.complete j nextBefore below
      exact ⟨y, (skipAt j (ite_eq_right atRow)).trans seen⟩

/-- The genuine chronological run records exactly the completed
old-ordinal interval with the original selector. Every actual emitting
row produces that selector value, not a separately guessed report. -/
theorem original_paper_serial_actual_reply_clock
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (stream : Nat → Bool) (cut fuel offset : Nat)
    {start finish : TrailingState p Q Sym Cmd} {rows : List (TrailingReport p Cmd Reply)}
    (actual : runTrailingSerialToReply M source stream cut fuel offset start =
      some (finish,rows)) :
    OriginalPaperSerialReplyClock start.work.header.ordinal cut rows := by
  have atCut {s : TrailingState p Q Sym Cmd} {j k : Nat} (hit : s.work.header.ordinal = cut) :
      runTrailingSerialToReply M source stream cut k j s = some (s, []) := by
    cases k <;> rw [runTrailingSerialToReply, ite_eq_left hit]
  induction fuel generalizing offset start finish rows with
  | zero =>
    by_cases hit : start.work.header.ordinal = cut
    · have same : (start, ([] : List (TrailingReport p Cmd Reply))) = (finish,rows) :=
        Option.some.inj ((atCut (j := offset) (k := 0) hit).symm.trans actual)
      have zeroRows : ([] : List (TrailingReport p Cmd Reply)) = rows := congrArg Prod.snd same
      subst rows
      exact paper_port_empty_reply_clock hit
    · simp [runTrailingSerialToReply, hit] at actual
  | succ fuel ih =>
    by_cases hit : start.work.header.ordinal = cut
    · have same : (start, ([] : List (TrailingReport p Cmd Reply))) = (finish,rows) :=
        Option.some.inj ((atCut (j := offset) (k := fuel+1) hit).symm.trans actual)
      have zeroRows : ([] : List (TrailingReport p Cmd Reply)) = rows := congrArg Prod.snd same
      subst rows
      exact paper_port_empty_reply_clock hit
    · by_cases before : start.work.header.ordinal < cut
      · simp only [runTrailingSerialToReply, ite_eq_right hit, ite_eq_left before] at actual
        generalize one : trailingStep M source
            (fun _ _ => if trailingAttemptsCoin M source start = true then stream offset else false)
            start = moved at actual
        cases moved with
        | none => cases actual
        | some tick =>
            obtain ⟨next, row⟩ := tick
            change (runTrailingSerialToReply M source stream cut fuel
              (if trailingAttemptsCoin M source start = true then offset+1 else offset) next).map
                (fun out => (out.1,row :: out.2)) = some (finish,rows) at actual
            generalize rest : runTrailingSerialToReply M source stream cut fuel
                (if trailingAttemptsCoin M source start = true then offset+1 else offset)
                next = residual at actual
            cases residual with
            | none => cases actual
            | some endObs =>
                obtain ⟨v, tail⟩ := endObs
                have observed : some (v,row :: tail) = some (finish,rows) := actual
                have same : (v,row :: tail) = (finish,rows) := Option.some.inj observed
                have sameRows : row :: tail = rows := congrArg Prod.snd same
                subst rows
                have clock := trailing_step_preserves_report_clock M source
                  (fun _ _ => if trailingAttemptsCoin M source start = true then stream offset else false)
                  one
                have later := ih _ rest
                exact paper_port_prepend_reply_clock clock.2.1 clock.2.2.1 before later
      · simp [runTrailingSerialToReply, hit, before] at actual

end TwoTapes.TrailingInput
