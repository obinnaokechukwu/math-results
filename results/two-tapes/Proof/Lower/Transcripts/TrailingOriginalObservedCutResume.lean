module

public import TrailingInputReportClock

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- Cut one actual successful chronological run at an earlier reply.
The rest runs from the exact reached state with exactly the unused
original fuel; the original list is not regenerated from a clock. -/
theorem trailing_original_observed_cut_retains_exact_tail
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (horizon cut fuel : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (inside : start.work.header.ordinal ≤ cut ∧ cut ≤ horizon)
    (observed : runTrailingToReply M source coins horizon fuel start = some (finish, rows)) :
    ∃ (mid : TrailingState p Q Sym Cmd) (before after : List (TrailingReport p Cmd Reply)),
      runTrailingToReply M source coins cut fuel start = some (mid, before) ∧
      rows = before ++ after ∧
      runTrailingToReply M source coins horizon (fuel - before.length) mid = some (finish, after) ∧
      before.length ≤ fuel := by
  induction fuel generalizing start finish rows with
  | zero =>
    by_cases atCut : start.work.header.ordinal = cut
    · refine ⟨start, [], rows, ?_, rfl, ?_, by simp⟩
      · simp [runTrailingToReply, atCut]
      · exact observed
    · have earlier : start.work.header.ordinal < cut := Nat.lt_of_le_of_ne inside.1 atCut
      have below : start.work.header.ordinal < horizon := Nat.lt_of_lt_of_le earlier inside.2
      simp [runTrailingToReply, Nat.ne_of_lt below] at observed
  | succ fuel ih =>
    by_cases atCut : start.work.header.ordinal = cut
    · refine ⟨start, [], rows, ?_, rfl, ?_, by simp⟩
      · simp [runTrailingToReply, atCut]
      · exact observed
    · have earlier : start.work.header.ordinal < cut := Nat.lt_of_le_of_ne inside.1 atCut
      have below : start.work.header.ordinal < horizon := Nat.lt_of_lt_of_le earlier inside.2
      have notHorizon := Nat.ne_of_lt below
      cases actualStep : trailingStep M source coins start with
      | none => simp [runTrailingToReply, notHorizon, below, actualStep] at observed
      | some tick =>
        obtain ⟨next, head⟩ := tick
        cases actualTail : runTrailingToReply M source coins horizon fuel next with
        | none => simp [runTrailingToReply, notHorizon, below, actualStep, actualTail] at observed
        | some tailRun =>
          obtain ⟨last, tail⟩ := tailRun
          have exactWhole : some (last, head :: tail) = some (finish, rows) := by
            simpa [runTrailingToReply, notHorizon, below, actualStep, actualTail] using observed
          have outcomes := Option.some.inj exactWhole
          have finalEq : last = finish := congrArg Prod.fst outcomes
          have rowsEq : head :: tail = rows := congrArg Prod.snd outcomes
          have stepClock := trailing_step_preserves_report_clock M source coins actualStep
          have stepWidth : (if head.reply.isSome then 1 else 0 : Nat) ≤ 1 := by
            cases head.reply <;> simp
          have still : next.work.header.ordinal ≤ cut := by
            rw [stepClock.2.2.1]
            exact Nat.le_trans (Nat.add_le_add_left stepWidth _) (Nat.succ_le_of_lt earlier)
          obtain ⟨mid, before, after, pref, literal, remains, paid⟩ :=
            ih (start := next) (finish := last) (rows := tail) ⟨still, inside.2⟩ actualTail
          refine ⟨mid, head :: before, after, ?_, ?_, ?_, ?_⟩
          · simp [runTrailingToReply, atCut, earlier, actualStep, pref]
          · exact rowsEq.symm.trans (congrArg (fun xs => head :: xs) literal)
          · rw [← finalEq]
            simpa only [List.length_cons, Nat.succ_sub_succ_eq_sub] using remains
          · exact Nat.succ_le_succ paid

/-- Two actual reply cuts expose the exact middle run. In particular
its input cursor, latch, work state, and coin counters are those of the
original entry tick, not a supplied replacement or reindexed stream. -/
theorem trailing_original_observed_between_cuts_own_run
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (horizon lo hi fuel : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (inside : start.work.header.ordinal ≤ lo ∧ lo ≤ hi ∧ hi ≤ horizon)
    (observed : runTrailingToReply M source coins horizon fuel start = some (finish, rows)) :
    ∃ (atLo atHi : TrailingState p Q Sym Cmd)
       (before body after : List (TrailingReport p Cmd Reply)),
      runTrailingToReply M source coins lo fuel start = some (atLo, before) ∧
      runTrailingToReply M source coins hi (fuel - before.length) atLo = some (atHi, body) ∧
      runTrailingToReply M source coins horizon (fuel - before.length - body.length) atHi =
        some (finish, after) ∧
      rows = before ++ (body ++ after) ∧ body.length ≤ fuel - before.length := by
  obtain ⟨atLo, before, rest, starts, split, remains, _⟩ :=
    trailing_original_observed_cut_retains_exact_tail M source coins horizon lo fuel
      ⟨inside.1, Nat.le_trans inside.2.1 inside.2.2⟩ observed
  have atLoEq := (trailing_observed_reply_cut_clock M source coins lo fuel starts).1
  have later : atLo.work.header.ordinal ≤ hi := by
    rw [atLoEq]
    exact inside.2.1
  obtain ⟨atHi, body, after, runChild, splitRest, exits, room⟩ :=
    trailing_original_observed_cut_retains_exact_tail M source coins horizon hi (fuel - before.length)
      ⟨later, inside.2.2⟩ remains
  exact ⟨atLo, atHi, before, body, after, starts, runChild, exits,
    split.trans (congrArg (fun u => before ++ u) splitRest), room⟩

/-- An actually completed interval can move its real input cursor at
most once per recorded tick. All fresh consulted positions lie inside
the corresponding finite half-open cursor interval. The entry latch is
already part of the real input state and is not an extra fresh read. -/
theorem trailing_original_observed_fresh_cursor_span
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (cut fuel : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins cut fuel start = some (finish, rows)) :
    start.cursor ≤ finish.cursor ∧ finish.cursor ≤ start.cursor + rows.length ∧
      ∀ row ∈ rows, ∀ seen : LatchedInput Cmd, row.consulted = some seen →
        start.cursor ≤ seen.position ∧ seen.position < start.cursor + rows.length ∧
          seen.position ≤ finish.cursor := by
  have immediate (s f : TrailingState p Q Sym Cmd) (rs : List (TrailingReport p Cmd Reply))
      (same : some (s, []) = some (f, rs)) :
      s.cursor ≤ f.cursor ∧ f.cursor ≤ s.cursor + rs.length ∧
        ∀ row ∈ rs, ∀ seen : LatchedInput Cmd, row.consulted = some seen →
          s.cursor ≤ seen.position ∧ seen.position < s.cursor + rs.length ∧
            seen.position ≤ f.cursor := by
    have outcomes := Option.some.inj same
    have place : s = f := congrArg Prod.fst outcomes
    have empty : [] = rs := congrArg Prod.snd outcomes
    subst f
    subst rs
    simp
  induction fuel generalizing start finish rows with
  | zero =>
    by_cases cutoff : start.work.header.ordinal = cut
    · exact immediate start finish rows
        (by simpa [runTrailingToReply, cutoff] using observed)
    · simp [runTrailingToReply, cutoff] at observed
  | succ fuel ih =>
    by_cases cutoff : start.work.header.ordinal = cut
    · exact immediate start finish rows
        (by simpa [runTrailingToReply, cutoff] using observed)
    · by_cases beforeCut : start.work.header.ordinal < cut
      · cases actualStep : trailingStep M source coins start with
        | none => simp [runTrailingToReply, cutoff, beforeCut, actualStep] at observed
        | some tick =>
          obtain ⟨next, head⟩ := tick
          cases actualTail : runTrailingToReply M source coins cut fuel next with
          | none => simp [runTrailingToReply, cutoff, beforeCut, actualStep, actualTail] at observed
          | some tailRun =>
            obtain ⟨last, tail⟩ := tailRun
            have literal : some (last, head :: tail) = some (finish, rows) := by
              simpa [runTrailingToReply, cutoff, beforeCut, actualStep, actualTail] using observed
            have outcomes := Option.some.inj literal
            have finalEq : last = finish := congrArg Prod.fst outcomes
            have rowsEq : head :: tail = rows := congrArg Prod.snd outcomes
            rw [← finalEq, ← rowsEq]
            obtain ⟨hCursor, _, _, stepLo, stepHi, tag⟩ :=
              trailing_step_preserves_report_clock M source coins actualStep
            obtain ⟨endLo, endHi, interval⟩ := ih actualTail
            refine ⟨Nat.le_trans stepLo endLo, ?_, ?_⟩
            · simp only [List.length_cons]
              omega
            · intro row member seen fresh
              rcases List.mem_cons.mp member with here | later
              · subst row
                have position : seen.position = start.cursor :=
                  (tag seen fresh).1.trans hCursor
                refine ⟨Nat.le_of_eq position.symm, ?_, ?_⟩
                · simp only [List.length_cons]
                  omega
                · rw [position]
                  exact Nat.le_trans stepLo endLo
              · obtain ⟨earliest, latest, lastAtLeast⟩ := interval row later seen fresh
                refine ⟨Nat.le_trans stepLo earliest, ?_, lastAtLeast⟩
                simp only [List.length_cons]
                omega
      · simp [runTrailingToReply, cutoff, beforeCut] at observed

end TwoTapes.TrailingInput
