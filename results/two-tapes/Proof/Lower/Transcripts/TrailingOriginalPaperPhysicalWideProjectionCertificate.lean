module

public import TrailingOriginalPaperPhysicalPortReferenceCertificate
public import TrailingOriginalPaperVirtualArityReference
import TrailingOriginalPaperPhysicalWideReferenceTransfer
import TrailingOriginalPaperPhysicalWideWorkClock

@[expose] public section

/-! The two actual paired wide-to-small connections with just the original
public type owners. This hides the private wide derivation, not either
same-source condition or the exact work-budget event. -/

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder

theorem original_paper_actual_wide_reference_certificate
    {p κ extra : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (wide : OriginalPaperPreWorkProgram p (κ+extra) Q Sym Γ) (encode : Bool → Γ) (blank : Γ)
    (source : CommandSchedule (StoreTuple κ)) (initial : ReplayState p Q Sym)
    (d L : Nat) (stream : Nat → Bool) :
    originalPaperPhysicalRawReferenceReportABIEvent wide encode blank blank
      (originalPaperWidenStoreSchedule (extra := extra) source) initial d L stream →
    originalPaperPhysicalRawReferenceReportABIEvent
      (originalPaperRestrictVirtualArity wide blank) encode blank blank source initial d L stream := by
  exact original_paper_actual_wide_reference_implies_small wide encode blank source initial d L stream

theorem original_paper_actual_wide_work_success_certificate
    {p κ extra : Nat} {Q Sym Γ : Type}
    (wide : OriginalPaperPreWorkProgram p (κ+extra) Q Sym Γ) (encode : Bool → Γ) (blank : Γ)
    (source : CommandSchedule (StoreTuple κ)) (initial : ReplayState p Q Sym)
    (stream : Nat → Bool) (m offset budget : Nat) :
    OriginalPaperPhysicalWorkSuccess wide encode blank
      (originalPaperWidenStoreSchedule (extra := extra) source) stream initial m offset budget ↔
    OriginalPaperPhysicalWorkSuccess
      (originalPaperRestrictVirtualArity wide blank) encode blank source stream initial m offset budget := by
  exact original_paper_actual_wide_work_success_iff_small wide encode blank source initial stream m offset budget

end TwoTapes.TrailingInput
