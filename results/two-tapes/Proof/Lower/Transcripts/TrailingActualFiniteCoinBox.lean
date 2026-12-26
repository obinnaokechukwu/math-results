module

public import TrailingInputPrefix
public import StagedFiniteCoinRectangularCore

@[expose] public section

/-! The genuine one-way input interpreter, before the last reply, uses one finite coin box. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

theorem trailing_actual_step_depends_on_current_coin_slot
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins other : CoinTable) (start : TrailingState p Q Sym Cmd)
    (same : coins start.work.header.ordinal start.work.header.nextCoin =
      other start.work.header.ordinal start.work.header.nextCoin) :
    trailingStep M source coins start = trailingStep M source other start := by
  have collected (xs : Fin p → Sym) :
      collectTrailingSample M source coins start xs = collectTrailingSample M source other start xs := by
    simp only [collectTrailingSample, same]
  cases read : scannedSymbols start.work with
  | none => simp [trailingStep,read]
  | some xs => simp [trailingStep,read,collected xs]

/-- A physical tick either resets the offset for the next output ordinal
or advances by at most one. It cannot consume unobserved randomness
because of the order of its possible input consultation. -/
theorem trailing_actual_step_coin_offset_grows_by_at_most_one
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable) {start next : TrailingState p Q Sym Cmd}
    {report : TrailingReport p Cmd Reply}
    (step : trailingStep M source coins start = some (next,report)) :
    next.work.header.nextCoin ≤ start.work.header.nextCoin + 1 := by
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
      change (if action.work.reply.isSome then 0 else
        if pick.coin.isSome then h.nextCoin + 1 else h.nextCoin) ≤ h.nextCoin + 1
      split
      · exact Nat.zero_le _
      · split <;> omega

/-- For the literal first-arrival trailing interpreter, every consulted
coin row is before this old reply cut; every offset is below the actual
known time bound. Clipping works for a whole optional observation,
including timeout and missing-input behavior. No finite accuracy law
is assumed, and no transition is appended after the chosen cut. -/
theorem trailing_actual_first_cut_agrees_on_finite_coin_box
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins other : CoinTable) (cut K fuel : Nat) (start : TrailingState p Q Sym Cmd)
    (hCoins : coinBoxAgreement cut K coins other)
    (budget : start.work.header.nextCoin + fuel ≤ K) :
    runTrailingToReply M source coins cut fuel start =
      runTrailingToReply M source other cut fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    by_cases arrived : start.work.header.ordinal = cut
    · simp [runTrailingToReply,arrived]
    · by_cases before : start.work.header.ordinal < cut
      · have agrees := trailing_actual_step_depends_on_current_coin_slot M source coins other start
          (hCoins _ _ before (by omega))
        cases tick : trailingStep M source coins start with
        | none =>
          have otherTick : trailingStep M source other start = none := agrees.symm.trans tick
          simp [runTrailingToReply,arrived,before,tick,otherTick]
        | some result =>
          rcases result with ⟨next,report⟩
          have otherTick : trailingStep M source other start = some (next,report) := agrees.symm.trans tick
          have bound := trailing_actual_step_coin_offset_grows_by_at_most_one M source coins tick
          have nextBudget : next.work.header.nextCoin + fuel ≤ K := by omega
          simp [runTrailingToReply,arrived,before,tick,otherTick,ih next nextBudget]
      · simp [runTrailingToReply,arrived,before]

/-- Equal bounded observations include all reports and timing, not just
emitted outputs. The finite random box is exactly the same object already
used by the original §7 fair-cylinder bridge. -/
theorem trailing_initial_observation_from_finite_coin_box
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable) (cut K fuel : Nat) (initial : ReplayState p Q Sym)
    (reset : initial.header.nextCoin = 0) (fuelFits : fuel ≤ K) :
    runTrailingToReply M source coins cut fuel (trailingInitial initial) =
      runTrailingToReply M source (extendCoinBox (restrictCoinBox cut K coins))
        cut fuel (trailingInitial initial) := by
  apply trailing_actual_first_cut_agrees_on_finite_coin_box M source coins _ cut K fuel (trailingInitial initial)
  · exact restrict_extend_coin_agreement cut K coins
  · change initial.header.nextCoin + fuel ≤ K
    simpa only [reset, Nat.zero_add] using fuelFits

end TwoTapes.TrailingInput
