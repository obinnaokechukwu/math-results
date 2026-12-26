module

public import AdaptiveCoinTreeCore
public import TrailingInputPrefix

@[expose] public section

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder

/-- Detect an attempted coin from observations strictly before that coin:
the branch cannot inspect the bit in order to decide whether to request it. -/
def trailingAttemptsCoin {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (s : TrailingState p Q Sym Cmd) : Bool :=
  match scannedSymbols s.work with
  | none => false
  | some xs =>
      let h := s.work.header
      let old := s.latch.map (fun x => x.symbol)
      match M.firstRequest h.control old xs with
      | .neither => false
      | .consult =>
          match checkedConsult source s.cursor h.ordinal with
          | none => false
          | some seen => M.coinAfterConsult h.control old seen.symbol xs
      | .coin => true

/-- Evaluate the actual transition with the one attempted bit frozen.
This remains `none` if that bit causes an invalid consultation. -/
theorem trailing_step_eq_attempt_gate {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (coins : CoinTable) (s : TrailingState p Q Sym Cmd) :
    trailingStep M source coins s =
      trailingStep M source
        (fun _ _ =>
          if trailingAttemptsCoin M source s then
            coins s.work.header.ordinal s.work.header.nextCoin
          else false) s := by
  cases hw : scannedSymbols s.work with
  | none => simp [trailingStep, hw]
  | some xs =>
      cases hr : M.firstRequest s.work.header.control
          (s.latch.map (fun x => x.symbol)) xs with
      | neither => simp [trailingAttemptsCoin, trailingStep, collectTrailingSample, hw, hr]
      | coin => simp [trailingAttemptsCoin, trailingStep, collectTrailingSample, hw, hr]
      | consult =>
          cases hc : checkedConsult source s.cursor s.work.header.ordinal with
          | none => simp [trailingAttemptsCoin, trailingStep, collectTrailingSample, hw, hr, hc]
          | some seen =>
              cases hb : M.coinAfterConsult s.work.header.control
                  (s.latch.map (fun x => x.symbol)) seen.symbol xs <;>
                simp [trailingAttemptsCoin, trailingStep, collectTrailingSample, hw, hr, hc, hb]

theorem trailing_coin_first_attempts_even_on_abort {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (s : TrailingState p Q Sym Cmd) (xs : Fin p → Sym)
    (hw : scannedSymbols s.work = some xs)
    (hr : M.firstRequest s.work.header.control (s.latch.map (fun x => x.symbol)) xs =
      .coin) :
    trailingAttemptsCoin M source s = true := by
  simp [trailingAttemptsCoin, hw, hr]

end TwoTapes.TrailingInput
