module

public import TrailingInputReportClock

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- The work positions scanned in these literal physical reports. -/
def trailingOriginalReportWorkFootprint {p : Nat} {Cmd Reply : Type}
    (rows : List (TrailingReport p Cmd Reply)) (cell : Cell p) : Prop :=
  ∃ row ∈ rows, cell.2 = row.workHeadsBefore cell.1

private def originalResolvedTrailingStep {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (h : Header p Q)
    (cursor : Nat) (latch : Option (LatchedInput Cmd)) (tape : TapeView p Sym)
    (xs : Fin p → Sym) (sample : TrailingSample Cmd) :
    TrailingState p Q Sym Cmd × TrailingReport p Cmd Reply :=
  let old := latch.map (fun x => x.symbol)
  let fresh := sample.fresh.map (fun x => x.symbol)
  let action := M.transition h.control old fresh xs sample.coin
  let fixed : Machine p Q Unit Sym Reply :=
    { requestsCoin := fun _ _ _ => sample.coin.isSome
      transition := fun _ _ _ _ => action.work }
  let next := advance fixed (fun _ _ => sample.coin.getD false) ⟨h, tape⟩ () xs
  let newCursor := if action.moveInputRight then cursor + 1 else cursor
  let newLatch := match sample.fresh with
    | none => latch
    | some seen => some seen
  let coinAddress := if sample.coin.isSome then some (h.ordinal, h.nextCoin) else none
  (⟨next.1, newCursor, newLatch⟩, ⟨cursor, h.heads, h.ordinal, coinAddress, sample.fresh, next.2⟩)

private theorem original_trailing_step_resolve {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (s : TrailingState p Q Sym Cmd) (xs : Fin p → Sym) (sample : TrailingSample Cmd)
    (scanned : scannedSymbols s.work = some xs)
    (picked : collectTrailingSample M source coins s xs = some sample) :
    trailingStep M source coins s =
      some (originalResolvedTrailingStep M s.work.header s.cursor s.latch s.work.tape xs sample) := by
  cases s
  simp [trailingStep, scanned, picked, originalResolvedTrailingStep] <;> rfl

private theorem original_trailing_step_actual_scan {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    {s next : TrailingState p Q Sym Cmd} {report : TrailingReport p Cmd Reply}
    (observed : trailingStep M source coins s = some (next, report)) :
    report.workHeadsBefore = s.work.header.heads ∧
      ∀ c : Cell p, c.2 ≠ report.workHeadsBefore c.1 → next.work.tape c = s.work.tape c := by
  cases scanned : scannedSymbols s.work with
  | none => simp [trailingStep, scanned] at observed
  | some xs =>
    cases picked : collectTrailingSample M source coins s xs with
    | none => simp [trailingStep, scanned, picked] at observed
    | some sample =>
      let out := originalResolvedTrailingStep M s.work.header s.cursor s.latch s.work.tape xs sample
      have equal : out = (next, report) :=
        Option.some.inj ((original_trailing_step_resolve M source coins s xs sample scanned picked).symm.trans observed)
      have heads : report.workHeadsBefore = s.work.header.heads := by
        calc
          _ = out.2.workHeadsBefore :=
            congrArg (fun r : TrailingReport p Cmd Reply => r.workHeadsBefore) (congrArg Prod.snd equal).symm
          _ = _ := rfl
      refine ⟨heads, ?_⟩
      intro c notAt
      have away : c.2 ≠ s.work.header.heads c.1 := by simpa only [heads] using notAt
      have stateEq : out.1 = next := congrArg Prod.fst equal
      rw [← stateEq]
      simp [out, originalResolvedTrailingStep, advance, away]

private theorem original_scanned_symbols_same_map {p : Nat} {Q Sym : Type}
    {d s : ReplayState p Q Sym} (header : d.header = s.header)
    (same : ∀ i : Fin p, d.tape (i, s.header.heads i) = s.tape (i, s.header.heads i)) :
    scannedSymbols d = scannedSymbols s := by
  let collect : (Fin p → Option Sym) → Option (Fin p → Sym) := fun cells =>
    if h : ∀ i, (cells i).isSome then some (fun i => (cells i).get (h i)) else none
  change collect (fun i => d.tape (i, d.header.heads i)) =
    collect (fun i => s.tape (i, s.header.heads i))
  rw [header]
  exact congrArg collect (funext same)

private theorem original_resolved_step_keeps_agreement {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (h : Header p Q)
    (cursor : Nat) (latch : Option (LatchedInput Cmd)) (xs : Fin p → Sym)
    (sample : TrailingSample Cmd) (foot : Cell p → Prop) (d s : TapeView p Sym)
    (same : ∀ c, foot c → d c = s c) :
    let rd := originalResolvedTrailingStep M h cursor latch d xs sample
    let rs := originalResolvedTrailingStep M h cursor latch s xs sample
    Agrees foot rd.1.work rs.1.work ∧ rd.1.cursor = rs.1.cursor ∧
      rd.1.latch = rs.1.latch ∧ rd.2 = rs.2 := by
  refine ⟨⟨rfl, ?_⟩, rfl, rfl, rfl⟩
  intro c member
  by_cases here : c.2 = h.heads c.1
  · simp [originalResolvedTrailingStep, advance, here]
  · simp [originalResolvedTrailingStep, advance, here, same c member]

private theorem original_trailing_work_step_replays {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    {foot : Cell p → Prop} {d s next : TrailingState p Q Sym Cmd}
    {report : TrailingReport p Cmd Reply}
    (observed : trailingStep M source coins s = some (next, report))
    (scans : ∀ i : Fin p, foot (i, report.workHeadsBefore i))
    (work : Agrees foot d.work s.work) (cursor : d.cursor = s.cursor) (latch : d.latch = s.latch) :
    ∃ dnext, trailingStep M source coins d = some (dnext, report) ∧
      Agrees foot dnext.work next.work ∧ dnext.cursor = next.cursor ∧ dnext.latch = next.latch := by
  have atHeads := (original_trailing_step_actual_scan M source coins observed).1
  have same : scannedSymbols d.work = scannedSymbols s.work :=
    original_scanned_symbols_same_map work.header (fun i => by
      apply work.tape
      rw [← atHeads]
      exact scans i)
  cases scanned : scannedSymbols s.work with
  | none => simp [trailingStep, scanned] at observed
  | some xs =>
    cases picked : collectTrailingSample M source coins s xs with
    | none => simp [trailingStep, scanned, picked] at observed
    | some sample =>
      have dscan : scannedSymbols d.work = some xs := same.trans scanned
      have dpick : collectTrailingSample M source coins d xs = some sample := by
        simpa only [collectTrailingSample, work.header, cursor, latch] using picked
      let ds := originalResolvedTrailingStep M s.work.header s.cursor s.latch d.work.tape xs sample
      let ss := originalResolvedTrailingStep M s.work.header s.cursor s.latch s.work.tape xs sample
      have normalizedD : trailingStep M source coins d = some ds := by
        simpa only [ds, work.header, cursor, latch] using
          (original_trailing_step_resolve M source coins d xs sample dscan dpick)
      have normalizedS : trailingStep M source coins s = some ss :=
        original_trailing_step_resolve M source coins s xs sample scanned picked
      have sPair : ss = (next, report) := Option.some.inj (normalizedS.symm.trans observed)
      have nEq : ss.1 = next := congrArg Prod.fst sPair
      have rEq : ss.2 = report := congrArg Prod.snd sPair
      have agree := original_resolved_step_keeps_agreement M s.work.header s.cursor s.latch xs sample
        foot d.work.tape s.work.tape work.tape
      change Agrees foot ds.1.work ss.1.work ∧ ds.1.cursor = ss.1.cursor ∧
        ds.1.latch = ss.1.latch ∧ ds.2 = ss.2 at agree
      have dReport : ds.2 = report := agree.2.2.2.trans rEq
      refine ⟨ds.1, ?_, ?_, ?_, ?_⟩
      · calc
          _ = some ds := normalizedD
          _ = some (ds.1, report) := by
            change some (ds.1, ds.2) = some (ds.1, report)
            rw [dReport]
      · exact nEq ▸ agree.1
      · exact nEq ▸ agree.2.1
      · exact nEq ▸ agree.2.2.1

private theorem original_run_at_first_cut {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (cut fuel : Nat) (start : TrailingState p Q Sym Cmd) (hit : start.work.header.ordinal = cut) :
    runTrailingToReply M source coins cut fuel start = some (start, []) := by
  cases fuel <;> simp [runTrailingToReply, hit]

private theorem original_observed_work_replays_on_cover
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (cut fuel : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)} {foot : Cell p → Prop}
    (observed : runTrailingToReply M source coins cut fuel start = some (finish, rows))
    (covers : ∀ r ∈ rows, ∀ i : Fin p, foot (i, r.workHeadsBefore i))
    (d : TrailingState p Q Sym Cmd)
    (work : Agrees foot d.work start.work)
    (cursor : d.cursor = start.cursor) (latch : d.latch = start.latch) :
    ∃ df, runTrailingToReply M source coins cut fuel d = some (df, rows) ∧
      Agrees foot df.work finish.work ∧ df.cursor = finish.cursor ∧ df.latch = finish.latch := by
  have immediate (K' : Nat) (s f patched : TrailingState p Q Sym Cmd)
      (rs : List (TrailingReport p Cmd Reply))
      (atCut : s.work.header.ordinal = cut)
      (obs : runTrailingToReply M source coins cut K' s = some (f, rs))
      (agree : Agrees foot patched.work s.work) (sameCursor : patched.cursor = s.cursor)
      (sameLatch : patched.latch = s.latch) :
      ∃ df, runTrailingToReply M source coins cut K' patched = some (df, rs) ∧
        Agrees foot df.work f.work ∧ df.cursor = f.cursor ∧ df.latch = f.latch := by
    have pair := Option.some.inj ((original_run_at_first_cut M source coins cut K' s atCut).symm.trans obs)
    have fs : s = f := congrArg Prod.fst pair
    have noRows : [] = rs := congrArg Prod.snd pair
    subst f
    subst rs
    refine ⟨patched, original_run_at_first_cut M source coins cut K' patched ?_,
      agree, sameCursor, sameLatch⟩
    rw [agree.header]
    exact atCut
  induction fuel generalizing start finish rows d with
  | zero =>
    by_cases atCut : start.work.header.ordinal = cut
    · exact immediate 0 start finish d rows atCut observed work cursor latch
    · simp [runTrailingToReply, atCut] at observed
  | succ fuel ih =>
    by_cases atCut : start.work.header.ordinal = cut
    · exact immediate (fuel + 1) start finish d rows atCut observed work cursor latch
    · by_cases beforeCut : start.work.header.ordinal < cut
      · cases actualStep : trailingStep M source coins start with
        | none => simp [runTrailingToReply, atCut, beforeCut, actualStep] at observed
        | some tick =>
          obtain ⟨next, head⟩ := tick
          cases actualTail : runTrailingToReply M source coins cut fuel next with
          | none => simp [runTrailingToReply, atCut, beforeCut, actualStep, actualTail] at observed
          | some tailRun =>
            obtain ⟨last, tail⟩ := tailRun
            have joined : some (last, head :: tail) = some (finish, rows) := by
              simpa [runTrailingToReply, atCut, beforeCut, actualStep, actualTail] using observed
            have pair := Option.some.inj joined
            have finalEq : last = finish := congrArg Prod.fst pair
            have rowsEq : head :: tail = rows := congrArg Prod.snd pair
            subst finish
            subst rows
            obtain ⟨dnext, dstep, dwork, dcursor, dlatch⟩ :=
              original_trailing_work_step_replays M source coins actualStep
                (covers head List.mem_cons_self) work cursor latch
            obtain ⟨df, result, restored, outCursor, outLatch⟩ :=
              ih actualTail (fun row member => covers row (List.mem_cons_of_mem head member))
                dnext dwork dcursor dlatch
            refine ⟨df, ?_, restored, outCursor, outLatch⟩
            have noStart : d.work.header.ordinal ≠ cut := by
              rw [work.header]
              exact atCut
            have dBefore : d.work.header.ordinal < cut := by
              rw [work.header]
              exact beforeCut
            simp [runTrailingToReply, noStart, dBefore, dstep, result]
      · simp [runTrailingToReply, atCut, beforeCut] at observed

/-- Agreement on the real scanned cells, with the actual entry
header, cursor and latch, is enough to reproduce the exact reports.
The tape outside the original footprint need not equal the true tape. -/
theorem trailing_original_observed_replays_on_report_work_footprint
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (cut fuel : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins cut fuel start = some (finish, rows))
    (decodeStart : TrailingState p Q Sym Cmd)
    (work : Agrees (trailingOriginalReportWorkFootprint rows) decodeStart.work start.work)
    (cursor : decodeStart.cursor = start.cursor) (latch : decodeStart.latch = start.latch) :
    ∃ decodeFinish, runTrailingToReply M source coins cut fuel decodeStart =
      some (decodeFinish, rows) ∧
      Agrees (trailingOriginalReportWorkFootprint rows) decodeFinish.work finish.work ∧
      decodeFinish.cursor = finish.cursor ∧ decodeFinish.latch = finish.latch := by
  exact original_observed_work_replays_on_cover M source coins cut fuel observed
    (fun report member _ => ⟨report, member, rfl⟩) decodeStart work cursor latch

/-- If a physical cell is not scanned in this genuinely completed
original interval, the actual work tape retains its entry value there. -/
theorem trailing_original_observed_preserves_unscanned_work_cell
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (cut fuel : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins cut fuel start = some (finish, rows))
    (cell : Cell p) (unscanned : ¬ trailingOriginalReportWorkFootprint rows cell) :
    finish.work.tape cell = start.work.tape cell := by
  have immediate (K' : Nat) (s f : TrailingState p Q Sym Cmd)
      (rs : List (TrailingReport p Cmd Reply)) (cutNow : s.work.header.ordinal = cut)
      (obs : runTrailingToReply M source coins cut K' s = some (f, rs)) :
      f.work.tape cell = s.work.tape cell := by
    have pair := Option.some.inj ((original_run_at_first_cut M source coins cut K' s cutNow).symm.trans obs)
    have eq : s = f := congrArg Prod.fst pair
    rw [← eq]
  induction fuel generalizing start finish rows with
  | zero =>
    by_cases atCut : start.work.header.ordinal = cut
    · exact immediate 0 start finish rows atCut observed
    · simp [runTrailingToReply, atCut] at observed
  | succ fuel ih =>
    by_cases atCut : start.work.header.ordinal = cut
    · exact immediate (fuel + 1) start finish rows atCut observed
    · by_cases beforeCut : start.work.header.ordinal < cut
      · cases actualStep : trailingStep M source coins start with
        | none => simp [runTrailingToReply, atCut, beforeCut, actualStep] at observed
        | some tick =>
          obtain ⟨next, head⟩ := tick
          cases actualTail : runTrailingToReply M source coins cut fuel next with
          | none => simp [runTrailingToReply, atCut, beforeCut, actualStep, actualTail] at observed
          | some tailRun =>
            obtain ⟨last, tail⟩ := tailRun
            have joined : some (last, head :: tail) = some (finish, rows) := by
              simpa [runTrailingToReply, atCut, beforeCut, actualStep, actualTail] using observed
            have pair := Option.some.inj joined
            have finalEq : last = finish := congrArg Prod.fst pair
            have rowsEq : head :: tail = rows := congrArg Prod.snd pair
            subst finish
            subst rows
            have keepHead : cell.2 ≠ head.workHeadsBefore cell.1 :=
              fun sameCell => unscanned ⟨head, List.mem_cons_self, sameCell⟩
            have keepTail : ¬ trailingOriginalReportWorkFootprint tail cell := by
              rintro ⟨later, member, sameCell⟩
              exact unscanned ⟨later, List.mem_cons_of_mem head member, sameCell⟩
            exact (ih actualTail keepTail).trans
              ((original_trailing_step_actual_scan M source coins actualStep).2 cell keepHead)
      · simp [runTrailingToReply, atCut, beforeCut] at observed

end TwoTapes.TrailingInput
