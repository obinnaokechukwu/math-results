module

public import TrailingInputPrefix

@[expose] public section

/-! A true original work-step projection. This does not specify a new
simulator: the actual checked sample and step remain hypotheses about
the one original trailing evaluator. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- Recover every constituent of an already observed original step
from exactly its actual scan and acquired sample. The input position
and reported coin address are the pre-step ones. -/
theorem original_paper_physical_step_projection
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (s target : TrailingState p Q Sym Cmd) (report : TrailingReport p Cmd Reply)
    (xs : Fin p → Sym) (sample : TrailingSample Cmd)
    (readWork : scannedSymbols s.work = some xs)
    (readSample : collectTrailingSample M source coins s xs = some sample)
    (actual : trailingStep M source coins s = some (target, report)) :
    let h := s.work.header
    let action := M.transition h.control (s.latch.map (fun old => old.symbol))
      (sample.fresh.map (fun fresh => fresh.symbol)) xs sample.coin
    target.work.header.control = action.work.control ∧
    target.work.header.heads = (fun i => h.heads i + (action.work.move i).offset) ∧
    target.work.header.ordinal = (if action.work.reply.isSome then h.ordinal + 1 else h.ordinal) ∧
    target.work.header.nextCoin =
      (if action.work.reply.isSome then 0 else if sample.coin.isSome then h.nextCoin + 1 else h.nextCoin) ∧
    target.work.tape = (fun c => if c.2 = h.heads c.1 then some (action.work.write c.1) else s.work.tape c) ∧
    target.cursor = (if action.moveInputRight then s.cursor + 1 else s.cursor) ∧
    target.latch = (match sample.fresh with | none => s.latch | some seen => some seen) ∧
    report.cursorBefore = s.cursor ∧ report.workHeadsBefore = h.heads ∧
    report.ordinalBefore = h.ordinal ∧
    report.coinAddress = (if sample.coin.isSome then some (h.ordinal, h.nextCoin) else none) ∧
    report.consulted = sample.fresh ∧ report.reply = action.work.reply := by
  intro h action
  let fixed : Machine p Q Unit Sym Reply :=
    { requestsCoin := fun _ _ _ => sample.coin.isSome
      transition := fun _ _ _ _ => action.work }
  let advanced := advance fixed (fun _ _ => sample.coin.getD false) s.work () xs
  let expectedState : TrailingState p Q Sym Cmd :=
    ⟨advanced.1, (if action.moveInputRight then s.cursor + 1 else s.cursor),
      (match sample.fresh with | none => s.latch | some seen => some seen)⟩
  let expectedReport : TrailingReport p Cmd Reply :=
    ⟨s.cursor, h.heads, h.ordinal,
      (if sample.coin.isSome then some (h.ordinal, h.nextCoin) else none),
      sample.fresh, advanced.2⟩
  have exactStep : trailingStep M source coins s = some (expectedState, expectedReport) := by
    simp [trailingStep, readWork, readSample, h, action, fixed, advanced, expectedState, expectedReport]
    rfl
  have pairEq : (target, report) = (expectedState, expectedReport) :=
    Option.some.inj (actual.symm.trans exactStep)
  have stateEq : target = expectedState := congrArg Prod.fst pairEq
  have reportEq : report = expectedReport := congrArg Prod.snd pairEq
  rw [stateEq, reportEq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end TwoTapes.TrailingInput
