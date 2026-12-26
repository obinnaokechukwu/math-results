module

public import TrailingAttemptGate

@[expose] public section

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder

/-- Successful sample classification agrees with the actual transition's coin.
A failed coin-first attempt has no such classification or successor. -/
theorem trailing_attempt_of_successful_collection {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable) (s : TrailingState p Q Sym Cmd) (xs : Fin p → Sym)
    (pick : TrailingSample Cmd) (hw : scannedSymbols s.work = some xs)
    (hc : collectTrailingSample M source coins s xs = some pick) :
    trailingAttemptsCoin M source s = pick.coin.isSome := by
  cases hf : M.firstRequest s.work.header.control (s.latch.map (fun x => x.symbol)) xs with
  | neither =>
      have hp : pick = ⟨none, none⟩ := by
        simpa [collectTrailingSample, hf, eq_comm] using hc
      simp [trailingAttemptsCoin, hw, hf, hp]
  | consult =>
      cases hs : checkedConsult source s.cursor s.work.header.ordinal with
      | none => simp [collectTrailingSample, hf, hs] at hc
      | some seen =>
          cases hb : M.coinAfterConsult s.work.header.control
              (s.latch.map (fun x => x.symbol)) seen.symbol xs <;>
            simp [collectTrailingSample, hf, hs, hb] at hc <;>
            rw [← hc] <;> simp [trailingAttemptsCoin, hw, hf, hs, hb]
  | coin =>
      cases hb : M.consultAfterCoin s.work.header.control (s.latch.map (fun x => x.symbol))
          xs (coins s.work.header.ordinal s.work.header.nextCoin)
      · simp [collectTrailingSample, hf, hb] at hc
        rw [← hc]
        simp [trailingAttemptsCoin, hw, hf]
      · cases hs : checkedConsult source s.cursor s.work.header.ordinal <;>
          simp [collectTrailingSample, hf, hb, hs] at hc
        rw [← hc]
        simp [trailingAttemptsCoin, hw, hf]

/-- Local lexicographic frontier and slot budget for actual successful
steps. It states strict advance on every real committed attempt, but
does not assert that every attempted read commits a transition. -/
theorem trailing_attempt_step_frontier
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable) {start next : TrailingState p Q Sym Cmd}
    {report : TrailingReport p Cmd Reply}
    (step : trailingStep M source coins start = some (next,report)) :
    next.work.header.nextCoin ≤ start.work.header.nextCoin + 1 ∧
    (start.work.header.ordinal < next.work.header.ordinal ∨
      start.work.header.ordinal = next.work.header.ordinal ∧
      start.work.header.nextCoin + (if trailingAttemptsCoin M source start then 1 else 0)
        ≤ next.work.header.nextCoin) := by
  cases read : scannedSymbols start.work with
  | none => simp [trailingStep,read] at step
  | some xs =>
    cases sampled : collectTrailingSample M source coins start xs with
    | none => simp [trailingStep,read,sampled] at step
    | some pick =>
      let h := start.work.header
      let old := start.latch.map (fun x => x.symbol)
      let fresh := pick.fresh.map (fun x => x.symbol)
      let action := M.transition h.control old fresh xs pick.coin
      let fixed : Machine p Q Unit Sym Reply :=
        { requestsCoin := fun _ _ _ => pick.coin.isSome
          transition := fun _ _ _ _ => action.work }
      let result := advance fixed (fun _ _ => pick.coin.getD false) start.work () xs
      let cursor := if action.moveInputRight then start.cursor + 1 else start.cursor
      let latch := match pick.fresh with
        | none => start.latch
        | some read => some read
      let address := if pick.coin.isSome then some (h.ordinal,h.nextCoin) else none
      let exactNext : TrailingState p Q Sym Cmd := ⟨result.1,cursor,latch⟩
      let exactReport : TrailingReport p Cmd Reply :=
        ⟨start.cursor,h.heads,h.ordinal,address,pick.fresh,result.2⟩
      have normal : trailingStep M source coins start = some (exactNext,exactReport) := by
        simp [trailingStep,read,sampled,exactNext,exactReport,cursor,latch,address,result,fixed,
          action,h,old,fresh] <;> rfl
      have identical : exactNext = next := congrArg Prod.fst (Option.some.inj (normal.symm.trans step))
      rw [← identical]
      have request := trailing_attempt_of_successful_collection M source coins start xs pick
        read sampled
      rw [request]
      change (if action.work.reply.isSome then 0 else
        if pick.coin.isSome then h.nextCoin + 1 else h.nextCoin) ≤ h.nextCoin + 1 ∧
        (h.ordinal < (if action.work.reply.isSome then h.ordinal+1 else h.ordinal) ∨
        h.ordinal = (if action.work.reply.isSome then h.ordinal+1 else h.ordinal) ∧
          h.nextCoin + (if pick.coin.isSome then 1 else 0) ≤
            (if action.work.reply.isSome then 0 else
              if pick.coin.isSome then h.nextCoin+1 else h.nextCoin))
      cases out : action.work.reply.isSome <;> cases use : pick.coin.isSome <;>
        simp [Nat.le_succ]

end TwoTapes.TrailingInput
