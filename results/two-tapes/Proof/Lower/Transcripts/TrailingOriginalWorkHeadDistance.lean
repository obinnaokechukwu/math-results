module

public import TrailingInputReportClock

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- On one literal original physical tick, the reported positions are
the actual pre-move heads, each scanned cell was present, motion is
by at most one on each work tape, and all other cells are unchanged. -/
theorem trailing_original_step_scans_and_unit_work_motion
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    {current next : TrailingState p Q Sym Cmd} {report : TrailingReport p Cmd Reply}
    (step : trailingStep M source coins current = some (next, report)) :
    report.workHeadsBefore = current.work.header.heads ∧
    (∀ i : Fin p, (current.work.tape (i, report.workHeadsBefore i)).isSome = true) ∧
    (∀ i : Fin p, current.work.header.heads i - 1 ≤ next.work.header.heads i ∧
      next.work.header.heads i ≤ current.work.header.heads i + 1) ∧
    (∀ c : Cell p, c.2 ≠ report.workHeadsBefore c.1 → next.work.tape c = current.work.tape c) := by
  cases scanned : scannedSymbols current.work with
  | none => simp [trailingStep, scanned] at step
  | some xs =>
    have allSome : ∀ i : Fin p, (current.work.tape (i, current.work.header.heads i)).isSome := by
      unfold scannedSymbols at scanned
      split at scanned
      · assumption
      · simp at scanned
    cases collected : collectTrailingSample M source coins current xs with
    | none => simp [trailingStep, scanned, collected] at step
    | some picked =>
      let h := current.work.header
      let old := current.latch.map (fun x => x.symbol)
      let fresh := picked.fresh.map (fun x => x.symbol)
      let action := M.transition h.control old fresh xs picked.coin
      let fixed : Machine p Q Unit Sym Reply :=
        { requestsCoin := fun _ _ _ => picked.coin.isSome
          transition := fun _ _ _ _ => action.work }
      let out := advance fixed (fun _ _ => picked.coin.getD false) current.work () xs
      let cursor := if action.moveInputRight then current.cursor + 1 else current.cursor
      let latch := match picked.fresh with
        | none => current.latch
        | some seen => some seen
      let address := if picked.coin.isSome then some (h.ordinal, h.nextCoin) else none
      let outState : TrailingState p Q Sym Cmd := ⟨out.1, cursor, latch⟩
      let outReport : TrailingReport p Cmd Reply :=
        ⟨current.cursor, h.heads, h.ordinal, address, picked.fresh, out.2⟩
      have literal : trailingStep M source coins current = some (outState, outReport) := by
        simp [trailingStep, scanned, collected, outState, outReport, out,
          cursor, latch, address, fixed, action, h, old, fresh] <;> rfl
      have pairEq := Option.some.inj (literal.symm.trans step)
      have stateEq : outState = next := congrArg Prod.fst pairEq
      have reportEq : outReport = report := congrArg Prod.snd pairEq
      have headsEq : report.workHeadsBefore = current.work.header.heads := by
        rw [← reportEq]
      refine ⟨headsEq, ?_, ?_, ?_⟩
      · rw [headsEq]
        exact allSome
      · intro i
        rw [← stateEq]
        change h.heads i - 1 ≤ h.heads i + (action.work.move i).offset ∧
          h.heads i + (action.work.move i).offset ≤ h.heads i + 1
        have unitLow : (-1 : Int) ≤ (action.work.move i).offset := by
          cases action.work.move i <;> decide
        have unitHigh : (action.work.move i).offset ≤ 1 := by
          cases action.work.move i <;> decide
        omega
      · intro c other
        have away : c.2 ≠ current.work.header.heads c.1 := by simpa only [headsEq] using other
        rw [← stateEq]
        change (if c.2 = current.work.header.heads c.1 then some (action.work.write c.1)
          else current.work.tape c) = current.work.tape c
        exact ite_eq_right away

/-- A completed actual original trace pays for every displacement
by its actual report length. Every cell scanned anywhere in the trace
already has a real symbol at its entry. The latter follows by the
first scan argument; it does not impose a total tape or a dummy bit. -/
theorem trailing_original_observed_work_distance_and_entry_symbols
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (cut fuel : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins cut fuel start = some (finish, rows)) :
    (∀ i : Fin p, start.work.header.heads i - (rows.length : Int) ≤ finish.work.header.heads i ∧
      finish.work.header.heads i ≤ start.work.header.heads i + (rows.length : Int)) ∧
    (∀ report ∈ rows, ∀ i : Fin p,
      (start.work.tape (i, report.workHeadsBefore i)).isSome = true ∧
      start.work.header.heads i - (rows.length : Int) ≤ report.workHeadsBefore i ∧
      report.workHeadsBefore i ≤ start.work.header.heads i + (rows.length : Int)) := by
  have immediate (f : Nat) (s t : TrailingState p Q Sym Cmd) (rs : List (TrailingReport p Cmd Reply))
      (atCut : s.work.header.ordinal = cut)
      (seen : runTrailingToReply M source coins cut f s = some (t, rs)) :
      (∀ i : Fin p, s.work.header.heads i - (rs.length : Int) ≤ t.work.header.heads i ∧
        t.work.header.heads i ≤ s.work.header.heads i + (rs.length : Int)) ∧
      (∀ report ∈ rs, ∀ i : Fin p, (s.work.tape (i, report.workHeadsBefore i)).isSome = true ∧
        s.work.header.heads i - (rs.length : Int) ≤ report.workHeadsBefore i ∧
        report.workHeadsBefore i ≤ s.work.header.heads i + (rs.length : Int)) := by
    have exactObs : some (s, []) = some (t, rs) := by
      cases f <;> simpa [runTrailingToReply, atCut] using seen
    have same : (s, []) = (t, rs) := Option.some.inj exactObs
    have endEq : s = t := congrArg Prod.fst same
    have noRows : [] = rs := congrArg Prod.snd same
    subst t
    subst rs
    simp
  induction fuel generalizing start finish rows with
  | zero =>
    by_cases atCut : start.work.header.ordinal = cut
    · exact immediate 0 start finish rows atCut observed
    · simp [runTrailingToReply, atCut] at observed
  | succ fuel ih =>
    by_cases atCut : start.work.header.ordinal = cut
    · exact immediate (fuel + 1) start finish rows atCut observed
    · by_cases below : start.work.header.ordinal < cut
      · cases physical : trailingStep M source coins start with
        | none => simp [runTrailingToReply, atCut, below, physical] at observed
        | some tick =>
          obtain ⟨next, head⟩ := tick
          cases later : runTrailingToReply M source coins cut fuel next with
          | none => simp [runTrailingToReply, atCut, below, physical, later] at observed
          | some rest =>
            obtain ⟨last, tail⟩ := rest
            have literal : some (last, head :: tail) = some (finish, rows) := by
              simpa [runTrailingToReply, atCut, below, physical, later] using observed
            have pairEq := Option.some.inj literal
            have resultEq : last = finish := congrArg Prod.fst pairEq
            have rowsEq : head :: tail = rows := congrArg Prod.snd pairEq
            subst finish
            subst rows
            have facts := trailing_original_step_scans_and_unit_work_motion M source coins physical
            have tailFacts := ih (start := next) (finish := last) (rows := tail) later
            have paidTicks : ((head :: tail).length : Int) = (tail.length : Int) + 1 := by simp
            refine ⟨?_, ?_⟩
            · intro i
              have x := facts.2.2.1 i
              have y := tailFacts.1 i
              rw [paidTicks]
              omega
            · intro report member i
              rcases List.mem_cons.mp member with same | inTail
              · subst report
                refine ⟨facts.2.1 i, ?_, ?_⟩
                · rw [facts.1, paidTicks]
                  omega
                · rw [facts.1, paidTicks]
                  omega
              · have x := facts.2.2.1 i
                have y := tailFacts.2 report inTail i
                have existsAtEntry : (start.work.tape (i, report.workHeadsBefore i)).isSome = true := by
                  by_cases repeats : report.workHeadsBefore i = head.workHeadsBefore i
                  · rw [repeats]
                    exact facts.2.1 i
                  · have stayed := facts.2.2.2 (i, report.workHeadsBefore i) repeats
                    rw [← stayed]
                    exact y.1
                refine ⟨existsAtEntry, ?_, ?_⟩ <;> rw [paidTicks] <;> omega
      · simp [runTrailingToReply, atCut, below] at observed

end TwoTapes.TrailingInput
