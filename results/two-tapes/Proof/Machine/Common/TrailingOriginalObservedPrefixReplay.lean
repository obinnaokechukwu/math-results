module

public import TrailingInputReportClock

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- Replay the actual request order for one successfully sampled tick.
A right-source comparison is demanded only if a fresh read actually
occurred, and then at that same original current position. -/
theorem trailing_original_collect_replays_consulted_source
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (left right : CommandSchedule Cmd)
    (coins : CoinTable) (current : TrailingState p Q Sym Cmd) (xs : Fin p → Sym)
    {picked : TrailingSample Cmd}
    (sampled : collectTrailingSample M left coins current xs = some picked)
    (agree : ∀ seen : LatchedInput Cmd, picked.fresh = some seen →
      left current.cursor = right current.cursor) :
    collectTrailingSample M right coins current xs = some picked := by
  have sameRead (equal : left current.cursor = right current.cursor) :
      checkedConsult left current.cursor current.work.header.ordinal =
        checkedConsult right current.cursor current.work.header.ordinal := by
    simp only [checkedConsult, equal]
  cases request : M.firstRequest current.work.header.control
      (current.latch.map (fun t => t.symbol)) xs with
  | neither =>
    simpa [collectTrailingSample, request] using sampled
  | consult =>
    cases read : checkedConsult left current.cursor current.work.header.ordinal with
    | none =>
      simp [collectTrailingSample, request, read] at sampled
    | some seen =>
      have through :
          (collectTrailingSample M left coins current xs).bind (fun sample => sample.fresh) =
            some seen := by
        simp [collectTrailingSample, request, read, Option.bind]
      rw [sampled] at through
      change picked.fresh = some seen at through
      calc
        _ = collectTrailingSample M left coins current xs := by
          simp [collectTrailingSample, request, sameRead (agree seen through)]
        _ = _ := sampled
  | coin =>
    cases requestsInput : M.consultAfterCoin current.work.header.control
        (current.latch.map (fun t => t.symbol)) xs
        (coins current.work.header.ordinal current.work.header.nextCoin) with
    | false =>
      simpa [collectTrailingSample, request, requestsInput] using sampled
    | true =>
      cases read : checkedConsult left current.cursor current.work.header.ordinal with
      | none =>
        simp [collectTrailingSample, request, requestsInput, read] at sampled
      | some seen =>
        have through :
            (collectTrailingSample M left coins current xs).bind (fun sample => sample.fresh) =
              some seen := by
          simp [collectTrailingSample, request, requestsInput, read, Option.bind]
        rw [sampled] at through
        change picked.fresh = some seen at through
        calc
          _ = collectTrailingSample M left coins current xs := by
            simp [collectTrailingSample, request, requestsInput, sameRead (agree seen through)]
          _ = _ := sampled

/-- One real trailing-machine tick is source-invariant at positions
which the observed tick does not consult. The exact work, latch,
coin address, cursor, and reply report all replay. -/
theorem trailing_original_step_replays_consulted_source
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (left right : CommandSchedule Cmd)
    (coins : CoinTable) {start finish : TrailingState p Q Sym Cmd}
    {report : TrailingReport p Cmd Reply}
    (observed : trailingStep M left coins start = some (finish, report))
    (agree : ∀ seen : LatchedInput Cmd, report.consulted = some seen →
      left seen.position = right seen.position) :
    trailingStep M right coins start = some (finish, report) := by
  cases scanned : scannedSymbols start.work with
  | none => simp [trailingStep, scanned] at observed
  | some xs =>
    cases sampled : collectTrailingSample M left coins start xs with
    | none => simp [trailingStep, scanned, sampled] at observed
    | some picked =>
      let readReport : TrailingState p Q Sym Cmd × TrailingReport p Cmd Reply → Option (LatchedInput Cmd) :=
        fun result => result.2.consulted
      have normalized : (trailingStep M left coins start).map readReport = some picked.fresh := by
        simp [trailingStep, scanned, sampled, readReport] <;> rfl
      have projected := congrArg (fun x : Option
          (TrailingState p Q Sym Cmd × TrailingReport p Cmd Reply) => x.map readReport) observed
      have readEq : report.consulted = picked.fresh :=
        Option.some.inj (projected.symm.trans normalized)
      obtain ⟨oldCursor, _, _, _, _, authentic⟩ :=
        trailing_step_preserves_report_clock M left coins observed
      have mayRead (seen : LatchedInput Cmd) (fresh : picked.fresh = some seen) :
          left start.cursor = right start.cursor := by
        have recorded : report.consulted = some seen := readEq.trans fresh
        have atCursor : seen.position = start.cursor := (authentic seen recorded).1.trans oldCursor
        rw [← atCursor]
        exact agree seen recorded
      have rightSample := trailing_original_collect_replays_consulted_source M left right coins start xs
        sampled mayRead
      simpa [trailingStep, scanned, sampled, rightSample] using observed

/-- A completed bounded original run depends on its genuinely consulted
input positions, not all possible positions below the reply cut.
The replacement source reproduces the exact same original run, with its
whole final configuration, chronological reports, and original coin table. -/
theorem trailing_original_observed_run_replays_consulted_source
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (left right : CommandSchedule Cmd)
    (coins : CoinTable) (cut fuel : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M left coins cut fuel start = some (finish, rows))
    (agree : ∀ row ∈ rows, ∀ seen : LatchedInput Cmd, row.consulted = some seen →
      left seen.position = right seen.position) :
    runTrailingToReply M right coins cut fuel start = some (finish, rows) := by
  induction fuel generalizing start finish rows with
  | zero => exact observed
  | succ fuel ih =>
    by_cases atCut : start.work.header.ordinal = cut
    · simpa [runTrailingToReply, atCut] using observed
    · by_cases beforeCut : start.work.header.ordinal < cut
      · cases leftStep : trailingStep M left coins start with
        | none => simp [runTrailingToReply, atCut, beforeCut, leftStep] at observed
        | some tick =>
          obtain ⟨next, head⟩ := tick
          cases leftTail : runTrailingToReply M left coins cut fuel next with
          | none => simp [runTrailingToReply, atCut, beforeCut, leftStep, leftTail] at observed
          | some tailResult =>
            obtain ⟨last, tail⟩ := tailResult
            have literal : some (last, head :: tail) = some (finish, rows) := by
              simpa [runTrailingToReply, atCut, beforeCut, leftStep, leftTail] using observed
            have pair := Option.some.inj literal
            have finalEq : last = finish := congrArg Prod.fst pair
            have rowsEq : head :: tail = rows := congrArg Prod.snd pair
            subst finish
            subst rows
            have rightStep := trailing_original_step_replays_consulted_source M left right coins leftStep
              (agree head List.mem_cons_self)
            have rightTail := ih leftTail (fun row member => agree row (List.mem_cons_of_mem head member))
            simp [runTrailingToReply, atCut, beforeCut, rightStep, rightTail]
      · simp [runTrailingToReply, atCut, beforeCut] at observed

end TwoTapes.TrailingInput

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- A completed bounded original run has its exact earlier first-reply
cut at the same input, fixed table and fuel. Its reports are literally a
prefix of the original physical reports, not guessed from the cut. -/
theorem trailing_original_observed_run_has_exact_cut_prefix
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (horizon cut fuel : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (inside : start.work.header.ordinal ≤ cut ∧ cut ≤ horizon)
    (observed : runTrailingToReply M source coins horizon fuel start = some (finish, rows)) :
    ∃ (mid : TrailingState p Q Sym Cmd) (before after : List (TrailingReport p Cmd Reply)),
      runTrailingToReply M source coins cut fuel start = some (mid, before) ∧
      rows = before ++ after := by
  induction fuel generalizing start finish rows with
  | zero =>
    by_cases atCut : start.work.header.ordinal = cut
    · refine ⟨start, [], rows, ?_, rfl⟩
      simp [runTrailingToReply, atCut]
    · have earlier : start.work.header.ordinal < cut := Nat.lt_of_le_of_ne inside.1 atCut
      have below : start.work.header.ordinal < horizon := Nat.lt_of_lt_of_le earlier inside.2
      simp [runTrailingToReply, Nat.ne_of_lt below] at observed
  | succ fuel ih =>
    by_cases atCut : start.work.header.ordinal = cut
    · refine ⟨start, [], rows, ?_, rfl⟩
      simp [runTrailingToReply, atCut]
    · have earlier : start.work.header.ordinal < cut := Nat.lt_of_le_of_ne inside.1 atCut
      have below : start.work.header.ordinal < horizon := Nat.lt_of_lt_of_le earlier inside.2
      have notHorizon := Nat.ne_of_lt below
      cases actualStep : trailingStep M source coins start with
      | none => simp [runTrailingToReply, notHorizon, below, actualStep] at observed
      | some tick =>
        obtain ⟨next, head⟩ := tick
        cases actualTail : runTrailingToReply M source coins horizon fuel next with
        | none => simp [runTrailingToReply, notHorizon, below, actualStep, actualTail] at observed
        | some rest =>
          obtain ⟨last, tail⟩ := rest
          have literal : some (last, head :: tail) = some (finish, rows) := by
            simpa [runTrailingToReply, notHorizon, below, actualStep, actualTail] using observed
          have rowsEq : head :: tail = rows := congrArg Prod.snd (Option.some.inj literal)
          have stepClock := trailing_step_preserves_report_clock M source coins actualStep
          have advanceOrd := stepClock.2.2.1
          have atMostOne : (if head.reply.isSome then 1 else 0 : Nat) ≤ 1 := by
            cases head.reply <;> simp
          have still : next.work.header.ordinal ≤ cut := by
            rw [advanceOrd]
            exact Nat.le_trans (Nat.add_le_add_left atMostOne _) (Nat.succ_le_of_lt earlier)
          obtain ⟨mid, before, after, pref, eq⟩ :=
            ih (start := next) (finish := last) (rows := tail) ⟨still, inside.2⟩ actualTail
          refine ⟨mid, head :: before, after, ?_, ?_⟩
          · simp [runTrailingToReply, atCut, earlier, actualStep, pref]
          · exact rowsEq.symm.trans (congrArg (fun u => head :: u) eq)

end TwoTapes.TrailingInput
