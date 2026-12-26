module

public import TrailingOriginalPaperPhysicalPortVirtualAritySerial
public import TrailingOriginalPaperVirtualArityReferenceTranscript
public import TrailingOriginalPaperPhysicalPortReferenceCertificate

@[expose] public section

/-! An accurate whole original wide report suffices for the actual
smaller original report at the same genuine chronological cap. -/

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder

private theorem paper_wide_compiled_word_is_literal_padding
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

private theorem paper_wide_literal_selector_projects
    {p κ extra : Nat} {Γ : Type}
    (rows : List (TrailingReport p (OriginalPaperParallelAction (κ+extra) Γ) (Fin (κ+extra) → Γ)))
    (d : Nat) :
    (trailingAbsoluteReplyAt rows d).map (originalPaperProjectWideReport (extra := extra)) =
      trailingAbsoluteReplyAt (rows.map (originalPaperProjectWideRawRow (extra := extra))) d := by
  unfold trailingAbsoluteReplyAt
  rw [List.map_findSome?, List.findSome?_map]
  apply congrArg (fun f => rows.findSome? f)
  funext r
  by_cases hit : r.ordinalBefore = d <;>
    simp [originalPaperProjectWideRawRow, hit]

private theorem paper_wide_raw_cap_projects
    {p κ extra : Nat} {Q Sym Γ : Type}
    (wide : OriginalPaperPreWorkProgram p (κ+extra) Q Sym Γ) (blank : Γ)
    (source : CommandSchedule (OriginalPaperParallelAction κ Γ)) (initial : ReplayState p Q Sym)
    (stream : Nat → Bool) (d L : Nat) :
    (trailingSerialLiteralAbsoluteReplyAtCap (originalPaperPreDriver wide)
      (originalPaperIdlePaddedSchedule (extra := extra) blank source) stream d L
      (originalPaperPhysicalRawStart initial)).map (originalPaperProjectWideReport (extra := extra)) =
    trailingSerialLiteralAbsoluteReplyAtCap
      (originalPaperPreDriver (originalPaperRestrictVirtualArity wide blank))
      source stream d L (originalPaperPhysicalRawStart initial) := by
  let start : OriginalPaperPhysicalRawState p (κ+extra) Q Sym Γ := originalPaperPhysicalRawStart initial
  have projection := original_paper_restrict_virtual_arity_serial wide blank source stream (d+1) L 0 start
  have round :
      (runTrailingSerialToReply (originalPaperPreDriver wide)
        (originalPaperIdlePaddedSchedule (extra := extra) blank source) stream (d+1) L 0 start).map
          (originalPaperProjectWideRawOutcome (extra := extra)) =
      runTrailingSerialToReply (originalPaperPreDriver (originalPaperRestrictVirtualArity wide blank))
        source stream (d+1) L 0 (originalPaperPhysicalRawStart initial) := projection
  unfold trailingSerialLiteralAbsoluteReplyAtCap
  change ((runTrailingSerialToReply (originalPaperPreDriver wide)
        (originalPaperIdlePaddedSchedule (extra := extra) blank source) stream (d+1) L 0 start).bind
          (fun r => trailingAbsoluteReplyAt r.2 d)).map (originalPaperProjectWideReport (extra := extra)) = _
  rw [← round]
  cases actual : runTrailingSerialToReply (originalPaperPreDriver wide)
      (originalPaperIdlePaddedSchedule (extra := extra) blank source) stream (d+1) L 0 start with
  | none => rfl
  | some out =>
      obtain ⟨last,rows⟩ := out
      exact paper_wide_literal_selector_projects rows d

/-- Correctness of the real wide whole report on the literal original
padded word implies correctness of the actual restricted report, with
the same physical program initialization, bits, ordinal and finite cap. -/
theorem original_paper_actual_wide_reference_implies_small
    {p κ extra : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (wide : OriginalPaperPreWorkProgram p (κ+extra) Q Sym Γ) (encode : Bool → Γ) (blank : Γ)
    (source : CommandSchedule (StoreTuple κ)) (initial : ReplayState p Q Sym)
    (d L : Nat) (stream : Nat → Bool) :
    originalPaperPhysicalRawReferenceReportABIEvent wide encode blank blank
      (originalPaperWidenStoreSchedule (extra := extra) source) initial d L stream →
    originalPaperPhysicalRawReferenceReportABIEvent
      (originalPaperRestrictVirtualArity wide blank) encode blank blank source initial d L stream := by
  intro hit
  obtain ⟨seen, reference, physical⟩ := hit
  let report := originalPaperProjectWideReport (extra := extra) seen
  have projectsReference := original_paper_wide_virtual_reference_scan (extra := extra) encode blank
    source (fun _ _ => false) (d+1)
  have derivedReference : (decode (originalVirtualStoreMachine encode blank) source
      (fun _ _ => false) (d+1) (originalVirtualStoreBlank (κ := κ) blank)).bind
        (fun out => scannedSymbols out.1) = some report :=
    projectsReference.symm.trans (congrArg
      (fun out => out.map (originalPaperProjectWideReport (extra := extra))) reference)
  have word := paper_wide_compiled_word_is_literal_padding (extra := extra) encode blank source
  rw [word] at physical
  have projectsReport := paper_wide_raw_cap_projects wide blank
    (originalPaperCompiledPreSource encode blank source) initial stream (d+1) L
  have derivedRaw : trailingSerialLiteralAbsoluteReplyAtCap
      (originalPaperPreDriver (originalPaperRestrictVirtualArity wide blank))
      (originalPaperCompiledPreSource encode blank source) stream (d+1) L
      (originalPaperPhysicalRawStart initial) = some report :=
    projectsReport.symm.trans (congrArg
     (fun out => out.map (originalPaperProjectWideReport (extra := extra))) physical)
  exact ⟨report,derivedReference,derivedRaw⟩

end TwoTapes.TrailingInput
