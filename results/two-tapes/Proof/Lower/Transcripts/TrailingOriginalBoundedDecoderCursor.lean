module

public import TrailingOriginalObservedCutResume

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- Erase only the numerical cursor position, not a command, work
head, coin address, ordinal, or whole reply. -/
def trailingOriginalForgetReportCursor {p : Nat} {Cmd Reply : Type}
    (r : TrailingReport p Cmd Reply) : TrailingReport p Cmd Reply :=
  { r with cursorBefore := 0 }

private theorem original_collect_unchanged_without_fresh_input
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (s : TrailingState p Q Sym Cmd) (cursor : Nat) (xs : Fin p → Sym) (sample : TrailingSample Cmd)
    (collected : collectTrailingSample M source coins s xs = some sample)
    (noneFresh : sample.fresh = none) :
    collectTrailingSample M source coins {s with cursor := cursor} xs = some sample := by
  cases request : M.firstRequest s.work.header.control (s.latch.map (fun t => t.symbol)) xs with
  | neither => simpa [collectTrailingSample, request] using collected
  | consult =>
    cases read : checkedConsult source s.cursor s.work.header.ordinal with
    | none => simp [collectTrailingSample, request, read] at collected
    | some seen =>
      have project : (collectTrailingSample M source coins s xs).map TrailingSample.fresh =
          some (some seen) := by
        simp [collectTrailingSample, request, read] <;> rfl
      rw [collected] at project
      change some sample.fresh = some (some seen) at project
      have fresh := Option.some.inj project
      rw [noneFresh] at fresh
      cases fresh
  | coin =>
    cases decideConsult : M.consultAfterCoin s.work.header.control
        (s.latch.map (fun t => t.symbol)) xs
        (coins s.work.header.ordinal s.work.header.nextCoin) with
    | false => simpa [collectTrailingSample, request, decideConsult] using collected
    | true =>
      cases read : checkedConsult source s.cursor s.work.header.ordinal with
      | none => simp [collectTrailingSample, request, decideConsult, read] at collected
      | some seen =>
        have project : (collectTrailingSample M source coins s xs).map TrailingSample.fresh =
            some (some seen) := by
          simp [collectTrailingSample, request, decideConsult, read] <;> rfl
        rw [collected] at project
        have fresh := Option.some.inj project
        change sample.fresh = some seen at fresh
        rw [noneFresh] at fresh
        cases fresh

private theorem original_cursor_retarget_no_fresh_step
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (cursor : Nat) {s next : TrailingState p Q Sym Cmd} {report : TrailingReport p Cmd Reply}
    (observed : trailingStep M source coins s = some (next, report))
    (noFresh : report.consulted = none) :
    ∃ decoded : TrailingState p Q Sym Cmd, ∃ r : TrailingReport p Cmd Reply,
      trailingStep M source coins {s with cursor := cursor} = some (decoded, r) ∧
      decoded = {next with cursor := decoded.cursor} ∧
      trailingOriginalForgetReportCursor r = trailingOriginalForgetReportCursor report := by
  cases scanned : scannedSymbols s.work with
  | none => simp [trailingStep, scanned] at observed
  | some xs =>
    cases collected : collectTrailingSample M source coins s xs with
    | none => simp [trailingStep, scanned, collected] at observed
    | some sample =>
      let h := s.work.header
      let old := s.latch.map (fun x => x.symbol)
      let fresh := sample.fresh.map (fun x => x.symbol)
      let action := M.transition h.control old fresh xs sample.coin
      let fixed : Machine p Q Unit Sym Reply :=
        { requestsCoin := fun _ _ _ => sample.coin.isSome
          transition := fun _ _ _ _ => action.work }
      let out := advance fixed (fun _ _ => sample.coin.getD false) s.work () xs
      let latch := match sample.fresh with
        | none => s.latch
        | some seen => some seen
      let address := if sample.coin.isSome then some (h.ordinal, h.nextCoin) else none
      let result (c : Nat) : TrailingState p Q Sym Cmd :=
        ⟨out.1, (if action.moveInputRight then c + 1 else c), latch⟩
      let event (c : Nat) : TrailingReport p Cmd Reply :=
        ⟨c, h.heads, h.ordinal, address, sample.fresh, out.2⟩
      have normalized : trailingStep M source coins s = some (result s.cursor, event s.cursor) := by
        simp [trailingStep, scanned, collected, result, event, out,
          latch, address, fixed, action, h, old, fresh] <;> rfl
      have pair := Option.some.inj (normalized.symm.trans observed)
      have ss : result s.cursor = next := congrArg Prod.fst pair
      have rr : event s.cursor = report := congrArg Prod.snd pair
      have noSample : sample.fresh = none := by
        rw [← rr] at noFresh
        exact noFresh
      have picked := original_collect_unchanged_without_fresh_input M source coins s cursor xs sample collected noSample
      have readAgain : scannedSymbols ({s with cursor := cursor} : TrailingState p Q Sym Cmd).work =
          some xs := scanned
      have replay : trailingStep M source coins {s with cursor := cursor} =
          some (result cursor, event cursor) := by
        simp [trailingStep, readAgain, picked, result, event, out,
          latch, address, fixed, action, h, old, fresh] <;> rfl
      refine ⟨result cursor, event cursor, replay, ?_, ?_⟩
      · exact congrArg (fun t : TrailingState p Q Sym Cmd => {t with cursor := (result cursor).cursor}) ss
      · have exactProjection :
            trailingOriginalForgetReportCursor (event s.cursor) =
              trailingOriginalForgetReportCursor report :=
          congrArg (fun r : TrailingReport p Cmd Reply => trailingOriginalForgetReportCursor r) rr
        exact (show trailingOriginalForgetReportCursor (event cursor) =
          trailingOriginalForgetReportCursor (event s.cursor) from rfl).trans exactProjection

/-- If no actual tick makes a fresh input consultation, the numerical
input cursor can be changed without changing work, latch, reply,
coin use, timing, or any report field other than that cursor. -/
theorem trailing_original_consult_free_run_can_retarget_input_cursor
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (cut fuel cursor : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins cut fuel start = some (finish, rows))
    (unread : ∀ r ∈ rows, r.consulted = none) :
    ∃ replayFinish replayRows,
      runTrailingToReply M source coins cut fuel {start with cursor := cursor} =
        some (replayFinish, replayRows) ∧
      replayFinish = {finish with cursor := replayFinish.cursor} ∧
      replayRows.map trailingOriginalForgetReportCursor =
        rows.map trailingOriginalForgetReportCursor := by
  have immediate (fuel cursor : Nat) (s f : TrailingState p Q Sym Cmd) (rs : List (TrailingReport p Cmd Reply))
      (atCut : s.work.header.ordinal = cut)
      (seen : runTrailingToReply M source coins cut fuel s = some (f, rs)) :
      ∃ replayFinish replayRows,
        runTrailingToReply M source coins cut fuel {s with cursor := cursor} =
          some (replayFinish, replayRows) ∧
        replayFinish = {f with cursor := replayFinish.cursor} ∧
        replayRows.map trailingOriginalForgetReportCursor = rs.map trailingOriginalForgetReportCursor := by
    have stable : some (s, []) = some (f, rs) := by
      cases fuel <;> simpa [runTrailingToReply, atCut] using seen
    have exactPair := Option.some.inj stable
    have fEq : s = f := congrArg Prod.fst exactPair
    have rEq : [] = rs := congrArg Prod.snd exactPair
    subst f
    subst rs
    refine ⟨{s with cursor := cursor}, [], ?_, rfl, rfl⟩
    cases fuel <;> simp [runTrailingToReply, atCut]
  induction fuel generalizing cursor start finish rows with
  | zero =>
    by_cases atCut : start.work.header.ordinal = cut
    · exact immediate 0 cursor start finish rows atCut observed
    · simp [runTrailingToReply, atCut] at observed
  | succ fuel ih =>
    by_cases atCut : start.work.header.ordinal = cut
    · exact immediate (fuel + 1) cursor start finish rows atCut observed
    · by_cases below : start.work.header.ordinal < cut
      · cases step : trailingStep M source coins start with
        | none => simp [runTrailingToReply, atCut, below, step] at observed
        | some tick =>
          obtain ⟨next, head⟩ := tick
          cases tailRun : runTrailingToReply M source coins cut fuel next with
          | none => simp [runTrailingToReply, atCut, below, step, tailRun] at observed
          | some result =>
            obtain ⟨last, tail⟩ := result
            have literal : some (last, head :: tail) = some (finish, rows) := by
              simpa [runTrailingToReply, atCut, below, step, tailRun] using observed
            have pair := Option.some.inj literal
            have fEq : last = finish := congrArg Prod.fst pair
            have rEq : head :: tail = rows := congrArg Prod.snd pair
            subst finish
            subst rows
            obtain ⟨decodedNext, decodedHead, actualHead, sameNext, projHead⟩ :=
              original_cursor_retarget_no_fresh_step M source coins cursor step (unread head List.mem_cons_self)
            have noTail (r : TrailingReport p Cmd Reply) (member : r ∈ tail) : r.consulted = none :=
              unread r (List.mem_cons_of_mem head member)
            obtain ⟨decodedFinish, decodedTail, actualTail, sameFinish, projTail⟩ :=
              ih (cursor := decodedNext.cursor) (start := next) (finish := last) (rows := tail) tailRun noTail
            rw [← sameNext] at actualTail
            refine ⟨decodedFinish, decodedHead :: decodedTail, ?_, sameFinish, ?_⟩
            · simp [runTrailingToReply, atCut, below, actualHead, actualTail]
            · simp only [List.map_cons, projHead, projTail]
      · simp [runTrailingToReply, atCut, below] at observed

/-- At or beyond the end of the actual finite source no successful
continuation can make a fresh read. Thus cap the serialized cursor
by T and leave the actual replay metadata except its numerical
input-cursor field unchanged. The bounded source in this theorem is
the same input schedule, not an assumed shortened probability model. -/
theorem trailing_original_actual_run_has_bounded_replay_cursor
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (T cut fuel : Nat) (sourceEnd : ∀ j : Nat, T ≤ j → source j = none)
    {start finish : TrailingState p Q Sym Cmd} {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins cut fuel start = some (finish, rows)) :
    ∃ replayFinish replayRows,
      runTrailingToReply M source coins cut fuel {start with cursor := min start.cursor T} =
        some (replayFinish, replayRows) ∧
      replayFinish = {finish with cursor := replayFinish.cursor} ∧
      replayRows.map trailingOriginalForgetReportCursor =
        rows.map trailingOriginalForgetReportCursor := by
  by_cases within : start.cursor ≤ T
  · rw [Nat.min_eq_left within]
    exact ⟨finish, rows, observed, rfl, rfl⟩
  · have beyond : T ≤ start.cursor := Nat.le_of_lt (Nat.lt_of_not_ge within)
    have authentic := (trailing_observed_reply_cut_clock M source coins cut fuel observed).2.2
    have span := (trailing_original_observed_fresh_cursor_span M source coins cut fuel observed).2.2
    have noRead (r : TrailingReport p Cmd Reply) (member : r ∈ rows) : r.consulted = none := by
      cases consult : r.consulted with
      | none => rfl
      | some seen =>
        have above : T ≤ seen.position := Nat.le_trans beyond (span r member seen consult).1
        have actual := ((authentic r member).2.2 seen consult).2.2
        rw [sourceEnd seen.position above] at actual
        cases actual
    rw [Nat.min_eq_right beyond]
    exact trailing_original_consult_free_run_can_retarget_input_cursor M source coins cut fuel T observed noRead

end TwoTapes.TrailingInput
