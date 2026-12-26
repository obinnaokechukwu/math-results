module

public import TrailingInputPrefix

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- A finite old command, if present, suffices to initialize the
decoder. Its synthetic zero *old tag* is never used as authority
for a new input consultation. -/
def trailingOriginalCanonicalOldLatch {Cmd : Type} (old : Option Cmd) :
    Option (LatchedInput Cmd) :=
  old.map (fun x => ⟨0, x⟩)

theorem trailing_original_canonical_old_latch_symbol {Cmd : Type} (old : Option Cmd) :
    (trailingOriginalCanonicalOldLatch old).map (fun x => x.symbol) = old := by
  cases old <;> rfl

private def trailingOriginalResolvedWithOldLatch {p : Nat} {Q Cmd Sym Reply : Type}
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

private theorem original_step_resolved_with_old_latch
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (s : TrailingState p Q Sym Cmd) (xs : Fin p → Sym) (sample : TrailingSample Cmd)
    (scanned : scannedSymbols s.work = some xs)
    (collected : collectTrailingSample M source coins s xs = some sample) :
    trailingStep M source coins s = some (trailingOriginalResolvedWithOldLatch M s xs sample) := by
  simp [trailingStep, scanned, collected, trailingOriginalResolvedWithOldLatch]
  rfl

/-- The original step is insensitive to the inherited input tag once
the old symbol has been fixed. Fresh actual consulted tags, commands,
coins, work actions and the entire observed report are unchanged. -/
theorem trailing_original_step_ignores_inherited_latch_position
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    {s next : TrailingState p Q Sym Cmd} {report : TrailingReport p Cmd Reply}
    (replacement : Option (LatchedInput Cmd))
    (sameSymbols : replacement.map (fun x => x.symbol) = s.latch.map (fun x => x.symbol))
    (observed : trailingStep M source coins s = some (next, report)) :
    ∃ moved, trailingStep M source coins {s with latch := replacement} = some (moved, report) ∧
      moved = {next with latch := moved.latch} ∧
      moved.latch.map (fun x => x.symbol) = next.latch.map (fun x => x.symbol) := by
  let start := {s with latch := replacement}
  cases scanned : scannedSymbols s.work with
  | none => simp [trailingStep, scanned] at observed
  | some xs =>
    cases sampled : collectTrailingSample M source coins s xs with
    | none => simp [trailingStep, scanned, sampled] at observed
    | some sample =>
      have sameSample : collectTrailingSample M source coins start xs =
          collectTrailingSample M source coins s xs := by
        simp only [collectTrailingSample, start, sameSymbols]
      have scannedAgain : scannedSymbols start.work = some xs := scanned
      have sampleAgain : collectTrailingSample M source coins start xs = some sample :=
        sameSample.trans sampled
      let actual := trailingOriginalResolvedWithOldLatch M s xs sample
      let moved := trailingOriginalResolvedWithOldLatch M start xs sample
      have actualStep : trailingStep M source coins s = some actual :=
        original_step_resolved_with_old_latch M source coins s xs sample scanned sampled
      have movedStep : trailingStep M source coins start = some moved :=
        original_step_resolved_with_old_latch M source coins start xs sample scannedAgain sampleAgain
      have realized : actual = (next, report) := Option.some.inj (actualStep.symm.trans observed)
      have sameReport : moved.2 = actual.2 := by
        simp only [moved, actual, trailingOriginalResolvedWithOldLatch, start, sameSymbols]
      have sameState : moved.1 = {actual.1 with latch := moved.1.latch} := by
        simp only [moved, actual, trailingOriginalResolvedWithOldLatch, start, sameSymbols]
      have continuedSymbols : moved.1.latch.map (fun x => x.symbol) =
          actual.1.latch.map (fun x => x.symbol) := by
        cases consulted : sample.fresh with
        | none =>
          simpa only [moved, actual, trailingOriginalResolvedWithOldLatch, consulted, start] using sameSymbols
        | some _seen =>
          simp only [moved, actual, trailingOriginalResolvedWithOldLatch, consulted]
      rw [realized] at sameReport sameState continuedSymbols
      change moved.2 = report at sameReport
      change moved.1 = {next with latch := moved.1.latch} at sameState
      change moved.1.latch.map (fun x => x.symbol) = next.latch.map (fun x => x.symbol) at continuedSymbols
      refine ⟨moved.1, ?_, sameState, continuedSymbols⟩
      change trailingStep M source coins start = some (moved.1, report)
      exact movedStep.trans (congrArg some
        (show moved = (moved.1, report) from Prod.ext rfl sameReport))

/-- Reinitializing the inherited latch from just its symbol reproduces
the whole original bounded tick report list on the same input and coin
table. No previously consulted numeric input address has to be advised.
Every newly consulted address still comes from the true scanner. -/
theorem trailing_original_run_ignores_inherited_latch_position
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (cut fuel : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (replacement : Option (LatchedInput Cmd))
    (sameSymbols : replacement.map (fun x => x.symbol) = start.latch.map (fun x => x.symbol))
    (observed : runTrailingToReply M source coins cut fuel start = some (finish, rows)) :
    ∃ decoded, runTrailingToReply M source coins cut fuel {start with latch := replacement} =
      some (decoded, rows) ∧ decoded = {finish with latch := decoded.latch} ∧
      decoded.latch.map (fun x => x.symbol) = finish.latch.map (fun x => x.symbol) := by
  have immediate (cap : Nat) (s f : TrailingState p Q Sym Cmd) (trace : List (TrailingReport p Cmd Reply))
      (old : Option (LatchedInput Cmd)) (same : old.map (fun x => x.symbol) = s.latch.map (fun x => x.symbol))
      (atCut : s.work.header.ordinal = cut)
      (obs : runTrailingToReply M source coins cut cap s = some (f, trace)) :
      ∃ decoded, runTrailingToReply M source coins cut cap {s with latch := old} =
        some (decoded, trace) ∧ decoded = {f with latch := decoded.latch} ∧
        decoded.latch.map (fun x => x.symbol) = f.latch.map (fun x => x.symbol) := by
    have shape : some (s, []) = some (f, trace) := by
      cases cap <;> simpa [runTrailingToReply, atCut] using obs
    have exactPair := Option.some.inj shape
    have eqState : f = s := (congrArg Prod.fst exactPair).symm
    have eqRows : trace = [] := (congrArg Prod.snd exactPair).symm
    subst f
    subst trace
    refine ⟨{s with latch := old}, ?_, rfl, same⟩
    cases cap <;> simp [runTrailingToReply, atCut]
  induction fuel generalizing start finish rows replacement with
  | zero =>
    by_cases atCut : start.work.header.ordinal = cut
    · exact immediate 0 start finish rows replacement sameSymbols atCut observed
    · simp [runTrailingToReply, atCut] at observed
  | succ fuel ih =>
    by_cases atCut : start.work.header.ordinal = cut
    · exact immediate (fuel + 1) start finish rows replacement sameSymbols atCut observed
    · by_cases below : start.work.header.ordinal < cut
      · cases step : trailingStep M source coins start with
        | none => simp [runTrailingToReply, atCut, below, step] at observed
        | some tick =>
          obtain ⟨next, report⟩ := tick
          cases tail : runTrailingToReply M source coins cut fuel next with
          | none => simp [runTrailingToReply, atCut, below, step, tail] at observed
          | some endPair =>
            obtain ⟨f, rs⟩ := endPair
            have literal : some (f, report :: rs) = some (finish, rows) := by
              simpa [runTrailingToReply, atCut, below, step, tail] using observed
            have samePair := Option.some.inj literal
            have fEq : finish = f := (congrArg Prod.fst samePair).symm
            have rowsEq : rows = report :: rs := (congrArg Prod.snd samePair).symm
            subst finish
            subst rows
            obtain ⟨moved, movedStep, movedShape, nextSymbols⟩ :=
              trailing_original_step_ignores_inherited_latch_position M source coins
                replacement sameSymbols step
            obtain ⟨decoded, decodedTail, endShape, endSymbols⟩ :=
              ih (start := next) (finish := f) (rows := rs) (replacement := moved.latch)
                nextSymbols tail
            rw [← movedShape] at decodedTail
            let retagged := {start with latch := replacement}
            change trailingStep M source coins retagged = some (moved, report) at movedStep
            have notYet : retagged.work.header.ordinal ≠ cut := atCut
            have stillBelow : retagged.work.header.ordinal < cut := below
            have finalRun : runTrailingToReply M source coins cut (fuel + 1) retagged =
                some (decoded, report :: rs) := by
              change runTrailingToReply M source coins cut (fuel + 1) retagged = _
              simp [runTrailingToReply, notYet, stillBelow, movedStep, decodedTail]
            exact ⟨decoded, finalRun, endShape, endSymbols⟩
      · simp [runTrailingToReply, atCut, below] at observed

end TwoTapes.TrailingInput
