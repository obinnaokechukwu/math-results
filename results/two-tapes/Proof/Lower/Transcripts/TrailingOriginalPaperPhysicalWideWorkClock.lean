module

public import TrailingOriginalPaperPhysicalPortVirtualAritySerial
public import TrailingOriginalPaperVirtualArityReference

@[expose] public section

/-! Exact work-bound equivalence between a wide p-physical-tape
normalized driver on the literal padded source and its smaller view. -/

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder

private theorem paper_wide_work_compiled_is_padded
    {κ extra : Nat} {Γ : Type} (encode : Bool → Γ) (blank : Γ)
    (source : CommandSchedule (StoreTuple κ)) :
    originalPaperCompiledPreSource encode blank
        (originalPaperWidenStoreSchedule (extra := extra) source) =
      originalPaperIdlePaddedSchedule (extra := extra) blank
        (originalPaperCompiledPreSource encode blank source) := by
  funext i
  cases same : source i with
  | none =>
      simp [originalPaperCompiledPreSource, originalPaperIdlePaddedSchedule,
        originalPaperWidenStoreSchedule, same]
  | some cmd =>
      simp only [originalPaperCompiledPreSource, originalPaperIdlePaddedSchedule,
        originalPaperWidenStoreSchedule, same, Option.map_some]
      exact congrArg some (original_paper_compiled_action_of_wide_store (extra := extra) encode blank cmd)

/-- For the same actual chronological stream the same work budget is
accepted by the original wide simulation if and only if it is accepted
by the actual smaller projected simulation. No timeout is discarded. -/
theorem original_paper_actual_wide_work_success_iff_small
    {p κ extra : Nat} {Q Sym Γ : Type}
    (wide : OriginalPaperPreWorkProgram p (κ+extra) Q Sym Γ) (encode : Bool → Γ) (blank : Γ)
    (source : CommandSchedule (StoreTuple κ)) (initial : ReplayState p Q Sym)
    (stream : Nat → Bool) (m offset budget : Nat) :
    OriginalPaperPhysicalWorkSuccess wide encode blank
      (originalPaperWidenStoreSchedule (extra := extra) source) stream initial m offset budget ↔
    OriginalPaperPhysicalWorkSuccess
      (originalPaperRestrictVirtualArity wide blank) encode blank source stream initial m offset budget := by
  let padded := originalPaperCompiledPreSource encode blank
    (originalPaperWidenStoreSchedule (extra := extra) source)
  let smallCmd := originalPaperCompiledPreSource encode blank source
  let W := originalPaperPreDriver wide
  let S := originalPaperPreDriver (originalPaperRestrictVirtualArity wide blank)
  let startW : OriginalPaperPhysicalRawState p (κ+extra) Q Sym Γ := originalPaperPhysicalRawStart initial
  let startS : OriginalPaperPhysicalRawState p κ Q Sym Γ := originalPaperPhysicalRawStart initial
  let output := originalPaperProjectWideRawOutcome
    (p := p) (κ := κ) (extra := extra) (Q := Q) (Sym := Sym) (Γ := Γ)
  let row := originalPaperProjectWideRawRow (p := p) (κ := κ) (extra := extra) (Γ := Γ)
  have word : padded = originalPaperIdlePaddedSchedule (extra := extra) blank smallCmd :=
    paper_wide_work_compiled_is_padded encode blank source
  have same (fuel : Nat) :
      (runTrailingSerialToReply W padded stream (m+1) fuel offset startW).map output =
        runTrailingSerialToReply S smallCmd stream (m+1) fuel offset startS := by
    rw [word]
    exact original_paper_restrict_virtual_arity_serial wide blank smallCmd stream
      (m+1) fuel offset startW
  change (∃ fuel finish rows, runTrailingSerialToReply W padded stream (m+1) fuel offset startW =
      some (finish, rows) ∧ originalPaperPhysicalWorkClock rows ≤ budget) ↔
    (∃ fuel finish rows, runTrailingSerialToReply S smallCmd stream (m+1) fuel offset startS =
      some (finish, rows) ∧ originalPaperPhysicalWorkClock rows ≤ budget)
  constructor
  · rintro ⟨fuel,last,rows,run,clock⟩
    have projectedRun : runTrailingSerialToReply S smallCmd stream (m+1) fuel offset startS =
        some (output (last,rows)) :=
      (same fuel).symm.trans (congrArg (fun out => out.map output) run)
    have paid : originalPaperPhysicalWorkClock (rows.map row) ≤ budget := by
      rw [original_paper_restrict_virtual_arity_work_clock (extra := extra) rows]
      exact clock
    exact ⟨fuel, (output (last,rows)).1, rows.map row, projectedRun, paid⟩
  · rintro ⟨fuel,last,rows,run,clock⟩
    have mapRun := (same fuel).trans run
    cases raw : runTrailingSerialToReply W padded stream (m+1) fuel offset startW with
    | none =>
        have impossible :
            (none : OriginalPaperPhysicalRawOutcome p κ Q Sym Γ) = some (last,rows) :=
          (congrArg (fun out => out.map output) raw).symm.trans mapRun
        cases impossible
    | some actual =>
        obtain ⟨final,billed⟩ := actual
        have samePair : output (final,billed) = (last,rows) :=
          Option.some.inj ((congrArg (fun out => out.map output) raw).symm.trans mapRun)
        have rowIdentity : billed.map row = rows := congrArg Prod.snd samePair
        have paid : originalPaperPhysicalWorkClock (billed.map row) ≤ budget :=
          rowIdentity.symm ▸ clock
        have equalClock : originalPaperPhysicalWorkClock (billed.map row) =
            originalPaperPhysicalWorkClock billed :=
          original_paper_restrict_virtual_arity_work_clock (extra := extra) billed
        exact ⟨fuel,final,billed,raw,equalClock ▸ paid⟩

end TwoTapes.TrailingInput
