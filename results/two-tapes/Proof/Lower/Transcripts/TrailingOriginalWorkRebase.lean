module

public import TrailingInputReportClock

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- Remove one fixed physical origin per tape. A read at local offset z
reads the original work tape at origin+z, without changing a symbol. -/
def trailingOriginalRebaseWork {p : Nat} {Q Sym : Type}
    (origin : Fin p → Int) (s : ReplayState p Q Sym) : ReplayState p Q Sym :=
  ⟨{ s.header with heads := fun i => s.header.heads i - origin i },
    fun c => s.tape (c.1, c.2 + origin c.1)⟩

def trailingOriginalRebaseState {p : Nat} {Q Cmd Sym : Type}
    (origin : Fin p → Int) (s : TrailingState p Q Sym Cmd) : TrailingState p Q Sym Cmd :=
  { s with work := trailingOriginalRebaseWork origin s.work }

/-- Only the pre-move work-head coordinates change. The actual consulted
source positions, coin row/index, clock and whole reply do not. -/
def trailingOriginalRebaseReport {p : Nat} {Cmd Reply : Type}
    (origin : Fin p → Int) (report : TrailingReport p Cmd Reply) : TrailingReport p Cmd Reply :=
  { report with workHeadsBefore := fun i => report.workHeadsBefore i - origin i }

private theorem trailing_original_rebased_work_reads_same
    {p : Nat} {Q Sym : Type} (origin : Fin p → Int) (s : ReplayState p Q Sym) :
    scannedSymbols (trailingOriginalRebaseWork origin s) = scannedSymbols s := by
  let read (cells : Fin p → Option Sym) : Option (Fin p → Sym) :=
    if h : ∀ i, (cells i).isSome then some (fun i => (cells i).get (h i)) else none
  change read (fun i => s.tape (i, s.header.heads i - origin i + origin i)) =
    read (fun i => s.tape (i, s.header.heads i))
  apply congrArg read
  funext i
  have restored : s.header.heads i - origin i + origin i = s.header.heads i := by omega
  rw [restored]

/-- This is the scan/write/move primitive literally invoked by
trailingStep on its already chosen actual action. -/
theorem trailing_original_advance_rebases_work
    {p : Nat} {Q Cmd Sym Reply : Type} (M : Machine p Q Cmd Sym Reply) (coins : CoinTable)
    (origin : Fin p → Int) (s : ReplayState p Q Sym) (cmd : Cmd) (xs : Fin p → Sym) :
    advance M coins (trailingOriginalRebaseWork origin s) cmd xs =
      (trailingOriginalRebaseWork origin (advance M coins s cmd xs).1, (advance M coins s cmd xs).2) := by
  let h := s.header
  let req := M.requestsCoin h.control cmd xs
  let act := M.transition h.control cmd xs (if req then some (coins h.ordinal h.nextCoin) else none)
  let ordinal := if act.reply.isSome then h.ordinal + 1 else h.ordinal
  let nextCoin := if act.reply.isSome then 0 else if req then h.nextCoin + 1 else h.nextCoin
  have heads : (fun i => h.heads i - origin i + (act.move i).offset) =
      (fun i => h.heads i + (act.move i).offset - origin i) := by
    funext i
    omega
  have tape :
      (fun c : Cell p => if c.2 = h.heads c.1 - origin c.1 then some (act.write c.1)
        else s.tape (c.1, c.2 + origin c.1)) =
      (fun c : Cell p => if c.2 + origin c.1 = h.heads c.1 then some (act.write c.1)
        else s.tape (c.1, c.2 + origin c.1)) := by
    funext c
    have same : c.2 = h.heads c.1 - origin c.1 ↔ c.2 + origin c.1 = h.heads c.1 := by omega
    by_cases atWrite : c.2 = h.heads c.1 - origin c.1
    · have translated := same.mp atWrite
      rw [ite_eq_left atWrite, ite_eq_left translated]
    · have untranslated : ¬ c.2 + origin c.1 = h.heads c.1 :=
        fun atHead => atWrite (same.mpr atHead)
      rw [ite_eq_right atWrite, ite_eq_right untranslated]
  change (ReplayState.mk
      (Header.mk act.control (fun i => h.heads i - origin i + (act.move i).offset) ordinal nextCoin)
      (fun c : Cell p => if c.2 = h.heads c.1 - origin c.1 then some (act.write c.1)
        else s.tape (c.1, c.2 + origin c.1)), act.reply) =
    (ReplayState.mk
      (Header.mk act.control (fun i => h.heads i + (act.move i).offset - origin i) ordinal nextCoin)
      (fun c : Cell p => if c.2 + origin c.1 = h.heads c.1 then some (act.write c.1)
        else s.tape (c.1, c.2 + origin c.1)), act.reply)
  rw [heads, tape]

private def trailingOriginalRebaseResolved {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (s : TrailingState p Q Sym Cmd)
    (xs : Fin p → Sym) (sample : TrailingSample Cmd) :
    TrailingState p Q Sym Cmd × TrailingReport p Cmd Reply :=
  let h := s.work.header
  let old := s.latch.map (fun x => x.symbol)
  let fresh := sample.fresh.map (fun x => x.symbol)
  let action := M.transition h.control old fresh xs sample.coin
  let fixed : Machine p Q Unit Sym Reply :=
    { requestsCoin := fun _ _ _ => sample.coin.isSome
      transition := fun _ _ _ _ => action.work }
  let out := advance fixed (fun _ _ => sample.coin.getD false) s.work () xs
  let cursor := if action.moveInputRight then s.cursor + 1 else s.cursor
  let latch := match sample.fresh with
    | none => s.latch
    | some seen => some seen
  let address := if sample.coin.isSome then some (h.ordinal, h.nextCoin) else none
  (⟨out.1, cursor, latch⟩, ⟨s.cursor, h.heads, h.ordinal, address, sample.fresh, out.2⟩)

private theorem trailing_original_rebase_resolves_step
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (s : TrailingState p Q Sym Cmd) (xs : Fin p → Sym) (sample : TrailingSample Cmd)
    (scanned : scannedSymbols s.work = some xs)
    (collected : collectTrailingSample M source coins s xs = some sample) :
    trailingStep M source coins s = some (trailingOriginalRebaseResolved M s xs sample) := by
  simp [trailingStep, scanned, collected, trailingOriginalRebaseResolved] <;> rfl

private theorem trailing_original_rebase_resolved_equivariance
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (origin : Fin p → Int) (s : TrailingState p Q Sym Cmd)
    (xs : Fin p → Sym) (sample : TrailingSample Cmd) :
    trailingOriginalRebaseResolved M (trailingOriginalRebaseState origin s) xs sample =
      (trailingOriginalRebaseState origin (trailingOriginalRebaseResolved M s xs sample).1,
        trailingOriginalRebaseReport origin (trailingOriginalRebaseResolved M s xs sample).2) := by
  let h := s.work.header
  let old := s.latch.map (fun x => x.symbol)
  let fresh := sample.fresh.map (fun x => x.symbol)
  let action := M.transition h.control old fresh xs sample.coin
  let fixed : Machine p Q Unit Sym Reply :=
    { requestsCoin := fun _ _ _ => sample.coin.isSome
      transition := fun _ _ _ _ => action.work }
  let bits : CoinTable := fun _ _ => sample.coin.getD false
  let out := advance fixed bits s.work () xs
  let shifted := advance fixed bits (trailingOriginalRebaseWork origin s.work) () xs
  let cursor := if action.moveInputRight then s.cursor + 1 else s.cursor
  let latch := match sample.fresh with
    | none => s.latch
    | some seen => some seen
  let address := if sample.coin.isSome then some (h.ordinal, h.nextCoin) else none
  change (TrailingState.mk shifted.1 cursor latch,
    TrailingReport.mk s.cursor (fun i => h.heads i - origin i) h.ordinal address sample.fresh shifted.2) =
    (TrailingState.mk (trailingOriginalRebaseWork origin out.1) cursor latch,
      TrailingReport.mk s.cursor (fun i => h.heads i - origin i) h.ordinal address sample.fresh out.2)
  have moveEq : shifted = (trailingOriginalRebaseWork origin out.1, out.2) :=
    trailing_original_advance_rebases_work fixed bits origin s.work () xs
  rw [moveEq]

/-- Change work-tape addresses only. The actual original step makes the
same consultation and coin decisions and emits the same whole reply. -/
theorem trailing_original_actual_step_rebases
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (origin : Fin p → Int) {s next : TrailingState p Q Sym Cmd} {report : TrailingReport p Cmd Reply}
    (observed : trailingStep M source coins s = some (next, report)) :
    trailingStep M source coins (trailingOriginalRebaseState origin s) =
      some (trailingOriginalRebaseState origin next, trailingOriginalRebaseReport origin report) := by
  cases scanned : scannedSymbols s.work with
  | none => simp [trailingStep, scanned] at observed
  | some xs =>
    cases collected : collectTrailingSample M source coins s xs with
    | none => simp [trailingStep, scanned, collected] at observed
    | some sample =>
      have sameScan : scannedSymbols (trailingOriginalRebaseState origin s).work = some xs :=
        (trailing_original_rebased_work_reads_same origin s.work).trans scanned
      have sameSample : collectTrailingSample M source coins (trailingOriginalRebaseState origin s) xs =
          some sample := collected
      let resolved := trailingOriginalRebaseResolved M s xs sample
      have resolution : trailingStep M source coins s = some resolved :=
        trailing_original_rebase_resolves_step M source coins s xs sample scanned collected
      have samePair : resolved = (next, report) := Option.some.inj (resolution.symm.trans observed)
      calc
        _ = some (trailingOriginalRebaseResolved M (trailingOriginalRebaseState origin s) xs sample) :=
          trailing_original_rebase_resolves_step M source coins _ xs sample sameScan sameSample
        _ = some (trailingOriginalRebaseState origin resolved.1, trailingOriginalRebaseReport origin resolved.2) :=
          congrArg some (trailing_original_rebase_resolved_equivariance M origin s xs sample)
        _ = _ := by rw [samePair]

/-- No original absolute work address has to be serialized for a child
replay. At the same numerical reply cut, fuel, initial control/cursor
and latch, the true replay has identical chronological outputs and
source/coin actions, with only its work-coordinate reports rebased. -/
theorem trailing_original_actual_completed_run_rebases
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (origin : Fin p → Int) (cut fuel : Nat)
    {start finish : TrailingState p Q Sym Cmd} {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins cut fuel start = some (finish, rows)) :
    runTrailingToReply M source coins cut fuel (trailingOriginalRebaseState origin start) =
      some (trailingOriginalRebaseState origin finish, rows.map (trailingOriginalRebaseReport origin)) := by
  have sameOrdinal (s : TrailingState p Q Sym Cmd) :
      (trailingOriginalRebaseState origin s).work.header.ordinal = s.work.header.ordinal := rfl
  have stop (t : Nat) (s f : TrailingState p Q Sym Cmd) (rs : List (TrailingReport p Cmd Reply))
      (atCut : s.work.header.ordinal = cut)
      (obs : runTrailingToReply M source coins cut t s = some (f, rs)) :
      runTrailingToReply M source coins cut t (trailingOriginalRebaseState origin s) =
        some (trailingOriginalRebaseState origin f, rs.map (trailingOriginalRebaseReport origin)) := by
    have shape : some (s, []) = some (f, rs) := by
      cases t <;> simpa [runTrailingToReply, atCut] using obs
    have pair := Option.some.inj shape
    have equalState : s = f := congrArg Prod.fst pair
    have equalRows : [] = rs := congrArg Prod.snd pair
    subst f
    subst rs
    cases t <;> simp [runTrailingToReply, sameOrdinal, atCut]
  induction fuel generalizing start finish rows with
  | zero =>
    by_cases atCut : start.work.header.ordinal = cut
    · exact stop 0 start finish rows atCut observed
    · simp [runTrailingToReply, atCut] at observed
  | succ fuel ih =>
    by_cases atCut : start.work.header.ordinal = cut
    · exact stop (fuel + 1) start finish rows atCut observed
    · by_cases below : start.work.header.ordinal < cut
      · cases physical : trailingStep M source coins start with
        | none => simp [runTrailingToReply, atCut, below, physical] at observed
        | some tick =>
          obtain ⟨next, head⟩ := tick
          cases rest : runTrailingToReply M source coins cut fuel next with
          | none => simp [runTrailingToReply, atCut, below, physical, rest] at observed
          | some nextOut =>
            obtain ⟨last, tail⟩ := nextOut
            have literal : some (last, head :: tail) = some (finish, rows) := by
              simpa [runTrailingToReply, atCut, below, physical, rest] using observed
            have pair := Option.some.inj literal
            have equalState : last = finish := congrArg Prod.fst pair
            have equalRows : head :: tail = rows := congrArg Prod.snd pair
            subst finish
            subst rows
            have shifted := trailing_original_actual_step_rebases M source coins origin physical
            have remaining := ih (start := next) (finish := last) (rows := tail) rest
            simp [runTrailingToReply, sameOrdinal, atCut, below, shifted, remaining]
      · simp [runTrailingToReply, atCut, below] at observed

end TwoTapes.TrailingInput
