module

public import TrailingInputReportClock

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- Actual bounded table observation can be rerun with any cap that
covers its own literal physical number of rows. No original global
remaining-cap number has to be transmitted to the decoder. -/
theorem trailing_original_completed_run_accepts_report_length_cap
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (cut fuel cap : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins cut fuel start = some (finish, rows))
    (enough : rows.length ≤ cap) :
    runTrailingToReply M source coins cut cap start = some (finish, rows) := by
  have immediate (fuel cap : Nat) (s t : TrailingState p Q Sym Cmd)
      (rs : List (TrailingReport p Cmd Reply)) (atCut : s.work.header.ordinal = cut)
      (seen : runTrailingToReply M source coins cut fuel s = some (t, rs)) :
      runTrailingToReply M source coins cut cap s = some (t, rs) := by
    have exactSeen : some (s, []) = some (t, rs) := by
      cases fuel <;> simpa [runTrailingToReply, atCut] using seen
    cases cap <;> simpa [runTrailingToReply, atCut] using exactSeen
  induction fuel generalizing cap start finish rows with
  | zero =>
    by_cases atCut : start.work.header.ordinal = cut
    · exact immediate 0 cap start finish rows atCut observed
    · simp [runTrailingToReply, atCut] at observed
  | succ fuel ih =>
    by_cases atCut : start.work.header.ordinal = cut
    · exact immediate (fuel + 1) cap start finish rows atCut observed
    · by_cases below : start.work.header.ordinal < cut
      · cases actual : trailingStep M source coins start with
        | none => simp [runTrailingToReply, atCut, below, actual] at observed
        | some tick =>
          obtain ⟨next, head⟩ := tick
          cases tailRun : runTrailingToReply M source coins cut fuel next with
          | none => simp [runTrailingToReply, atCut, below, actual, tailRun] at observed
          | some rest =>
            obtain ⟨last, tail⟩ := rest
            have literal : some (last, head :: tail) = some (finish, rows) := by
              simpa [runTrailingToReply, atCut, below, actual, tailRun] using observed
            have pair := Option.some.inj literal
            have sameLast : last = finish := congrArg Prod.fst pair
            have sameRows : head :: tail = rows := congrArg Prod.snd pair
            subst finish
            subst rows
            cases cap with
            | zero => simp at enough
            | succ cap =>
              have tailEnough : tail.length ≤ cap := by simpa only [List.length_cons, Nat.succ_le_succ_iff] using enough
              have exactTail := ih (cap := cap) (start := next) (finish := last) (rows := tail)
                tailRun tailEnough
              simp [runTrailingToReply, atCut, below, actual, exactTail]
      · simp [runTrailingToReply, atCut, below] at observed

/-- A genuine original output immediately resets the ordinal coin-row
counter, even if the preceding ordinal requested no coin on this tick. -/
theorem trailing_original_emitting_step_resets_coin_row
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    {s next : TrailingState p Q Sym Cmd} {report : TrailingReport p Cmd Reply}
    (step : trailingStep M source coins s = some (next, report))
    (emitting : report.reply.isSome = true) :
    next.work.header.nextCoin = 0 := by
  cases scanned : scannedSymbols s.work with
  | none => simp [trailingStep, scanned] at step
  | some xs =>
    cases collected : collectTrailingSample M source coins s xs with
    | none => simp [trailingStep, scanned, collected] at step
    | some picked =>
      let h := s.work.header
      let old := s.latch.map (fun x => x.symbol)
      let fresh := picked.fresh.map (fun x => x.symbol)
      let action := M.transition h.control old fresh xs picked.coin
      let fixed : Machine p Q Unit Sym Reply :=
        { requestsCoin := fun _ _ _ => picked.coin.isSome
          transition := fun _ _ _ _ => action.work }
      let out := advance fixed (fun _ _ => picked.coin.getD false) s.work () xs
      let cursor := if action.moveInputRight then s.cursor + 1 else s.cursor
      let latch := match picked.fresh with
        | none => s.latch
        | some seen => some seen
      let address := if picked.coin.isSome then some (h.ordinal, h.nextCoin) else none
      let outState : TrailingState p Q Sym Cmd := ⟨out.1, cursor, latch⟩
      let outReport : TrailingReport p Cmd Reply :=
        ⟨s.cursor, h.heads, h.ordinal, address, picked.fresh, out.2⟩
      have literal : trailingStep M source coins s = some (outState, outReport) := by
        simp [trailingStep, scanned, collected, outState, outReport, out,
          cursor, latch, address, fixed, action, h, old, fresh] <;> rfl
      have pairEq := Option.some.inj (literal.symm.trans step)
      have stateEq : outState = next := congrArg Prod.fst pairEq
      have reportEq : outReport = report := congrArg Prod.snd pairEq
      have actualEmit : action.work.reply.isSome = true := by
        rw [← reportEq] at emitting
        exact emitting
      rw [← stateEq]
      change (if action.work.reply.isSome then 0 else
          if picked.coin.isSome then h.nextCoin + 1 else h.nextCoin) = 0
      exact ite_eq_left actualEmit

/-- The original table decoder starts with coin index zero whenever
its starting state is the first actual arrival at a new reply cut,
not just an arbitrary state with the requested ordinal. -/
theorem trailing_original_fresh_reply_cut_has_zero_coin_index
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (cut fuel : Nat) {start finish : TrailingState p Q Sym Cmd} {rows : List (TrailingReport p Cmd Reply)}
    (below : start.work.header.ordinal < cut)
    (observed : runTrailingToReply M source coins cut fuel start = some (finish, rows)) :
    finish.work.header.nextCoin = 0 := by
  induction fuel generalizing start finish rows with
  | zero => simp [runTrailingToReply, Nat.ne_of_lt below] at observed
  | succ fuel ih =>
    have notCut := Nat.ne_of_lt below
    cases actual : trailingStep M source coins start with
    | none => simp [runTrailingToReply, notCut, below, actual] at observed
    | some tick =>
      obtain ⟨next, head⟩ := tick
      cases rest : runTrailingToReply M source coins cut fuel next with
      | none => simp [runTrailingToReply, notCut, below, actual, rest] at observed
      | some result =>
        obtain ⟨last, tail⟩ := result
        have literal : some (last, head :: tail) = some (finish, rows) := by
          simpa [runTrailingToReply, notCut, below, actual, rest] using observed
        have same : last = finish := congrArg Prod.fst (Option.some.inj literal)
        subst finish
        by_cases still : next.work.header.ordinal < cut
        · exact ih (start := next) (finish := last) (rows := tail) still rest
        · have clock := (trailing_step_preserves_report_clock M source coins actual).2.2.1
          have incrBound : (if head.reply.isSome then 1 else 0 : Nat) ≤ 1 := by
            cases head.reply <;> simp
          have atCut : next.work.header.ordinal = cut := by omega
          have emits : head.reply.isSome = true := by
            cases e : head.reply with
            | none =>
              simp [e] at clock
              omega
            | some _ => rfl
          have terminal : runTrailingToReply M source coins cut fuel next = some (next, []) := by
            cases fuel <;> simp [runTrailingToReply, atCut]
          have lastEq : next = last := congrArg Prod.fst (Option.some.inj (terminal.symm.trans rest))
          rw [← lastEq]
          exact trailing_original_emitting_step_resets_coin_row M source coins actual emits

end TwoTapes.TrailingInput
