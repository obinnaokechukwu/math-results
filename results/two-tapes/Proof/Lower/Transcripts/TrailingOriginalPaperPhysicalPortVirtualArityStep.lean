module

public import TrailingOriginalPaperPhysicalPortVirtualArity

@[expose] public section

/-! One actual p-physical-tape transition for a larger virtual arity,
projected to the first κ original virtual tapes. This preserves the
whole physical state, not merely the reported answer. -/

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder

def originalPaperIdlePaddedSchedule {κ extra : Nat} {Γ : Type}
    (blank : Γ) (small : CommandSchedule (OriginalPaperParallelAction κ Γ)) :
    CommandSchedule (OriginalPaperParallelAction (κ+extra) Γ) :=
  fun n => (small n).map (originalPaperIdlePaddedAction (extra := extra) blank)

def originalPaperProjectWideLatch {κ extra : Nat} {Γ : Type}
    (wide : LatchedInput (OriginalPaperParallelAction (κ+extra) Γ)) :
    LatchedInput (OriginalPaperParallelAction κ Γ) :=
  ⟨wide.position, originalPaperProjectWideAction (extra := extra) wide.symbol⟩

def originalPaperProjectWideRawState {p κ extra : Nat} {Q Sym Γ : Type}
    (wide : TrailingState p (OriginalPaperPreDriverPhase Q) Sym
      (OriginalPaperParallelAction (κ+extra) Γ)) :
    TrailingState p (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction κ Γ) :=
  ⟨wide.work, wide.cursor, wide.latch.map (originalPaperProjectWideLatch (extra := extra))⟩

def originalPaperProjectWideRawRow {p κ extra : Nat} {Γ : Type}
    (r : TrailingReport p (OriginalPaperParallelAction (κ+extra) Γ) (Fin (κ+extra) → Γ)) :
    TrailingReport p (OriginalPaperParallelAction κ Γ) (Fin κ → Γ) :=
  ⟨r.cursorBefore, r.workHeadsBefore, r.ordinalBefore, r.coinAddress,
    r.consulted.map (originalPaperProjectWideLatch (extra := extra)),
    r.reply.map (originalPaperProjectWideReport (extra := extra))⟩

private theorem paper_project_padded_latch {κ extra : Nat} {Γ : Type}
    (blank : Γ) (n : Nat) (cmd : OriginalPaperParallelAction κ Γ) :
    originalPaperProjectWideLatch (extra := extra)
      ⟨n, originalPaperIdlePaddedAction (extra := extra) blank cmd⟩ = ⟨n, cmd⟩ :=
  congrArg (fun x : OriginalPaperParallelAction κ Γ => (⟨n,x⟩ : LatchedInput _))
    (original_paper_wide_action_project_padding (extra := extra) blank cmd)

/-- The genuine wide raw transition, including unreadable/timeout
None, correctly projects to the actual same physical small transition
on the same input cursor, chronological bit, latch and work tapes. -/
theorem original_paper_restrict_virtual_arity_step
    {p κ extra : Nat} {Q Sym Γ : Type}
    (wide : OriginalPaperPreWorkProgram p (κ+extra) Q Sym Γ)
    (blank : Γ) (source : CommandSchedule (OriginalPaperParallelAction κ Γ))
    (coins : CoinTable)
    (state : TrailingState p (OriginalPaperPreDriverPhase Q) Sym
      (OriginalPaperParallelAction (κ+extra) Γ)) :
    (trailingStep (originalPaperPreDriver wide) (originalPaperIdlePaddedSchedule blank source)
      coins state).map
        (fun out => (originalPaperProjectWideRawState (extra := extra) out.1,
          originalPaperProjectWideRawRow (extra := extra) out.2)) =
      trailingStep (originalPaperPreDriver (originalPaperRestrictVirtualArity wide blank))
        source coins (originalPaperProjectWideRawState (extra := extra) state) := by
  cases scan : scannedSymbols state.work with
  | none =>
      simp [trailingStep, originalPaperProjectWideRawState, scan]
  | some xs =>
      cases phase : state.work.header.control with
      | working q =>
          cases request : wide.asks q xs with
          | false =>
              cases out : (wide.workTick q xs none).reply <;>
                simp [trailingStep, collectTrailingSample, originalPaperPreDriver,
                  originalPaperRestrictVirtualArity, originalPaperPortCoinRequest,
                  originalPaperPreWorkLift, originalPaperProjectWideRawState,
                  originalPaperProjectWideRawRow, scan, phase, request, advance, out]
          | true =>
              cases out : (wide.workTick q xs
                  (some (coins state.work.header.ordinal state.work.header.nextCoin))).reply <;>
                simp [trailingStep, collectTrailingSample, originalPaperPreDriver,
                  originalPaperRestrictVirtualArity, originalPaperPortCoinRequest,
                  originalPaperPreWorkLift, originalPaperProjectWideRawState,
                  originalPaperProjectWideRawRow, scan, phase, request, advance, out]
      | inputReady q =>
          by_cases legal : state.cursor ≤ state.work.header.ordinal
          · cases action : source state.cursor with
            | none =>
                simp [trailingStep, collectTrailingSample, originalPaperPreDriver,
                  originalPaperRestrictVirtualArity, originalPaperProjectWideRawState,
                  originalPaperIdlePaddedSchedule, checkedConsult, scan, phase, legal, action]
            | some cmd =>
                simp [trailingStep, collectTrailingSample, originalPaperPreDriver,
                  originalPaperRestrictVirtualArity, originalPaperProjectWideRawState,
                  originalPaperProjectWideRawRow, originalPaperIdlePaddedSchedule,
                  checkedConsult, scan, phase, legal, action, advance, paper_project_padded_latch]
          · simp [trailingStep, collectTrailingSample, originalPaperPreDriver,
              originalPaperRestrictVirtualArity, originalPaperProjectWideRawState,
              checkedConsult, scan, phase, legal]

end TwoTapes.TrailingInput
