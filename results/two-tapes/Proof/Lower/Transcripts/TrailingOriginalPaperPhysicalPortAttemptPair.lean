module

public import TrailingOriginalPaperPhysicalPortSamplePair
public import TrailingAttemptGate

@[expose] public section

/-! Exact chronological coin-attempt synchronization. In the actual
two port controllers a coin-first instruction cannot consult input,
so an invalid consultation never erases a previously spent coin. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- With no consultation after a coin, the actual attempt bit agrees
with the presence of a coin in the acquired sample at any fixed bit.
This is not true of a general coin-first aborting controller. -/
private theorem original_paper_port_attempt_eq_sample_coin
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (state : TrailingState p Q Sym Cmd)
    (noAfter : ∀ (q : Q) (prior : Option Cmd) (xs : Fin p → Sym) (b : Bool),
      M.consultAfterCoin q prior xs b = false) :
    trailingAttemptsCoin M source state =
      (((scannedSymbols state.work).bind fun xs =>
        collectTrailingSample M source (fun _ _ => false) state xs).bind
          (fun sample => sample.coin)).isSome := by
  cases hw : scannedSymbols state.work with
  | none => simp [trailingAttemptsCoin, hw]
  | some xs =>
    cases hr : M.firstRequest state.work.header.control
        (state.latch.map (fun v => v.symbol)) xs with
    | neither => simp [trailingAttemptsCoin, collectTrailingSample, hw, hr]
    | coin =>
        have h := noAfter state.work.header.control (state.latch.map (fun v => v.symbol)) xs false
        simp [trailingAttemptsCoin, collectTrailingSample, hw, hr, h]
    | consult =>
        cases hc : checkedConsult source state.cursor state.work.header.ordinal with
        | none => simp [trailingAttemptsCoin, collectTrailingSample, hw, hr, hc]
        | some seen =>
            cases ha : M.coinAfterConsult state.work.header.control
                (state.latch.map (fun v => v.symbol)) seen.symbol xs <;>
              simp [trailingAttemptsCoin, collectTrailingSample, hw, hr, hc, ha]

/-- The unchanged chronological runner requests the same bit index in
both genuine physical port states, though their local row addresses
and counters can differ. -/
theorem original_paper_physical_port_same_attempt
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) (encode : Bool → Γ) (dummy : Γ)
    (source : CommandSchedule (StoreTuple κ))
    {raw : OriginalPaperPhysicalRawState p κ Q Sym Γ}
    {store : OriginalPaperPhysicalStoreState p κ Q Sym}
    (pair : OriginalPaperPhysicalPortLink source raw store) :
    trailingAttemptsCoin (originalPaperPreDriver program)
      (originalPaperCompiledPreSource encode dummy source) raw =
    trailingAttemptsCoin (originalPaperStorePreAdapter program encode dummy) source store := by
  rw [original_paper_port_attempt_eq_sample_coin (originalPaperPreDriver program)
        (originalPaperCompiledPreSource encode dummy source) raw (fun _ _ _ _ => rfl),
      original_paper_port_attempt_eq_sample_coin (originalPaperStorePreAdapter program encode dummy)
        source store (fun _ _ _ _ => rfl)]
  have scan := original_paper_physical_port_same_scan pair
  cases hs : scannedSymbols store.work with
  | none =>
      have hr : scannedSymbols raw.work = none := scan.trans hs
      simp only [hr, Option.bind_none]
  | some xs =>
      have hr : scannedSymbols raw.work = some xs := scan.trans hs
      simp only [hr, Option.bind_some]
      rw [original_paper_physical_port_same_sample program encode dummy source pair xs false]
      cases collectTrailingSample (originalPaperStorePreAdapter program encode dummy)
        source (fun _ _ => false) store xs <;> rfl

end TwoTapes.TrailingInput
