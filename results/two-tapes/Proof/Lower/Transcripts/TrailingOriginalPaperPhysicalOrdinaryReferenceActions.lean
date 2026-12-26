module

public import TrailingOriginalPaperPhysicalOrdinaryChronology

@[expose] public section

/-! The manuscript's ordinary whole pre-report on arbitrary parallel
virtual actions, and its exact same-word canonical specialization. -/

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder

/-- A literal virtual tape action writes each supplied symbol and then
moves its own head. Unit is only a chronological step marker; the
public whole pre-report is the scan of the resulting state. -/
def originalPaperLiteralParallelVirtualMachine (κ : Nat) (Γ : Type) :
    Machine κ Unit (OriginalPaperParallelAction κ Γ) Γ Unit where
  requestsCoin := fun _ _ _ => false
  transition := fun _ actions _ _ =>
    ⟨(), fun i => (actions i).1, fun i => (actions i).2, some ()⟩

/-- This is the ordinary report at absolute pre-report index r, for any
fixed parallel virtual action input. Report zero precedes any virtual
action; report r uses exactly the first r actual tape actions. The
physical reply is the literal observed ordinary driver reply. -/
def OriginalPaperOrdinaryPreReportEvent
    {p κ : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ) (virtualBlank : Γ)
    (actions : CommandSchedule (OriginalPaperParallelAction κ Γ)) (initial : ReplayState p Q Sym)
    (r L : Nat) (stream : Nat → Bool) : Prop :=
  ∃ expected : Fin κ → Γ,
    (decode (originalPaperLiteralParallelVirtualMachine κ Γ) actions
      (fun _ _ => false) r (originalVirtualStoreBlank (κ := κ) virtualBlank)).bind
        (fun out => scannedSymbols out.1) = some expected ∧
    trailingSerialLiteralAbsoluteReplyAtCap (originalPaperOrdinaryLiteralPreDriver M)
      actions stream r L (originalPaperOrdinaryLiteralStart initial) = some expected

/-- The exact entire deterministic virtual prefix on literal compiled
parallel actions is the same original store prefix. -/
theorem original_paper_compiled_parallel_virtual_prefix
    {κ : Nat} {Γ : Type} (encode : Bool → Γ) (virtualBlank : Γ)
    (source : CommandSchedule (StoreTuple κ)) (coins : CoinTable)
    (steps : Nat) (initial : ReplayState κ Unit Γ) :
    decode (originalPaperLiteralParallelVirtualMachine κ Γ)
      (originalPaperCompiledPreSource encode virtualBlank source) coins steps initial =
    decode (originalVirtualStoreMachine encode virtualBlank) source coins steps initial := by
  let wide := originalPaperLiteralParallelVirtualMachine κ Γ
  let store := originalVirtualStoreMachine (κ := κ) encode virtualBlank
  let actions := originalPaperCompiledPreSource encode virtualBlank source
  have stepEq (start : ReplayState κ Unit Γ) :
      decodeStep wide actions coins start = decodeStep store source coins start := by
    cases cmd : source start.header.ordinal with
    | none =>
        have absent : actions start.header.ordinal = none := by
          simp only [actions, originalPaperCompiledPreSource, cmd, Option.map_none]
        unfold decodeStep
        rw [absent, cmd]
        rfl
    | some input =>
        have present : actions start.header.ordinal =
            some (originalPaperCompiledVirtualAction encode virtualBlank input) := by
          simp only [actions, originalPaperCompiledPreSource, cmd, Option.map_some]
        unfold decodeStep
        rw [present, cmd]
        cases scan : scannedSymbols start <;> rfl
  change decode wide actions coins steps initial = decode store source coins steps initial
  induction steps generalizing initial with
  | zero => rfl
  | succ n ih =>
      simp only [decode, stepEq]
      cases decodeStep store source coins initial with
      | none => rfl
      | some step =>
          obtain ⟨next,a⟩ := step
          change (decode wide actions coins n next).bind
              (fun (finish,later) => some (finish,a::later)) =
            (decode store source coins n next).bind
              (fun (finish,later) => some (finish,a::later))
          rw [ih next]

/-- Ordinary pre-report d+1 is exactly the canonical post-action report
at d on the same original word, cap and physical coin stream. -/
theorem original_paper_ordinary_canonical_report_iff_pre_report
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ) (encode : Bool → Γ) (virtualBlank : Γ)
    (source : CommandSchedule (StoreTuple κ)) (initial : ReplayState p Q Sym)
    (d L : Nat) (stream : Nat → Bool) :
    OriginalPaperOrdinaryRawReferenceEvent M encode virtualBlank source initial d L stream ↔
      OriginalPaperOrdinaryPreReportEvent M virtualBlank
        (originalPaperCompiledPreSource encode virtualBlank source) initial (d+1) L stream := by
  unfold OriginalPaperOrdinaryRawReferenceEvent OriginalPaperOrdinaryPreReportEvent
  rw [original_paper_compiled_parallel_virtual_prefix]

end TwoTapes.TrailingInput
