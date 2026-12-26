module

public import StagedOriginalSamplePopCore
public import TrailingOriginalGrossAccuracyRow
public import TrailingOriginalPaperPhysicalPortDesignatedReply
public import TrailingOriginalPaperPhysicalPortWorkBudget
import TrailingOriginalPaperPhysicalPortReferenceCorrectness

@[expose] public section

/-! Pointwise transfer from the one genuine whole virtual report,
on the same original finite input, to one original store tuple.
An absent raw cap reply does not count as success. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.BalancedRateWindows TwoTapes.ReplyCutResource

/-- Completion at a specific cap and equality to the one real
post-move scan of the original virtual tape word. The deterministic
reference starts blank and its coin argument is the constant stream. -/
def originalPaperPhysicalRawReferenceReportABIEvent
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ)
    (encode : Bool → Γ) (dummy virtualBlank : Γ)
    (source : CommandSchedule (StoreTuple κ)) (initial : ReplayState p Q Sym)
    (d L : Nat) (stream : Nat → Bool) : Prop :=
  ∃ expected : Fin κ → Γ,
    (decode (originalVirtualStoreMachine encode dummy) source (fun _ _ => false) (d+1)
      (originalVirtualStoreBlank (κ := κ) virtualBlank)).bind (fun out => scannedSymbols out.1) =
      some expected ∧
    trailingSerialLiteralAbsoluteReplyAtCap (originalPaperPreDriver program)
      (originalPaperCompiledPreSource encode dummy source) stream (d+1) L
      (originalPaperPhysicalRawStart initial) = some expected

/-- Genuine success of the raw whole tape report is sufficient for
the old selected store tuple on that exact sample and cap. The
same command and both true ordinal tests occur in the conclusion. -/
theorem original_paper_canonical_reference_report_abi_implies_selected_correct
    {p κ half H r N : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ)
    (encode : Bool → Γ) (distinct : encode false ≠ encode true) (dummy virtualBlank : Γ)
    (initial : ReplayState p Q Sym) (stream : Nat → Bool) (L : Nat)
    (T unit : Nat) (unitPos : 0 < unit) (hb : 0 < 2 * half) (swing : H * r ≤ 2 * half)
    (leafDiv : 64 ∣ 4 * ((2 * half) * unit))
    (queryWidth : (2 * half) ^ H * (4 * ((2 * half) * unit)) = N)
    (timeFits : N+N ≤ T)
    (sample : LabelTreeSample half (Fin κ → Fin r) H) (words : Fin κ → Fin N → Bool)
    (v : Parent (2 * half) H) (j : Fin (2 * half))
    (k : Fin (childWidth (2 * half) H (4 * ((2 * half) * unit)) v.1 / 64)) :
    let q := (2 * half) * unit
    let width := childWidth (2 * half) H (4 * q) v.1
    let lo := parentStart (2 * half) H (4 * q) N v + j.val * width
    let d := trailingSelectedAbsoluteOrdinal lo q (width / 64) k
    let query := sourceLeafCommand (samplePopTable unit sample) N (4 * q)
    let source := paperBinaryStoreCommands N T words query
    originalPaperPhysicalRawReferenceReportABIEvent program encode dummy virtualBlank
      source initial d L stream →
    ((trailingSerialLiteralAbsoluteReplyAtCap (originalPaperPreDriver program)
      (originalPaperCompiledPreSource encode dummy source) stream (d+1) L
      (originalPaperPhysicalRawStart initial)).bind
        (fun reply => (source d).map (fun cmd => originalVirtualStoreReportReply encode cmd reply))) =
      some (sourceTrueSelectedTuple q (width / 64) query N lo (fun i => List.ofFn (words i)) k) := by
  intro q width lo d query source hit
  have paid : originalPaperPhysicalRawReferenceReportEvent program encode dummy virtualBlank
      source initial d L stream := hit
  exact original_paper_canonical_reference_report_implies_selected_correct program encode distinct dummy virtualBlank initial stream L
    T unit unitPos hb swing leafDiv queryWidth timeFits sample words v j k paid

end TwoTapes.TrailingInput
