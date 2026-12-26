module

public import TrailingOriginalPaperPhysicalOrdinaryPreModel
public import TrailingOriginalPaperPhysicalPortReferenceCertificate

@[expose] public section

/-! The original usual physical Machine protocol with actual chronology.
A phase tag records whether a new action may be read. No auxiliary
tape, new random stream, or additional report is introduced. -/

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder

/-- Literal ordinary machine actions on p physical tapes. On a work tick,
use the source Machine requests and transition directly. A report hands
control to an input-only phase. That next phase is stationary, consumes
no random bit and just replaces the previous held action. -/
def originalPaperOrdinaryLiteralPreDriver
    {p κ : Nat} {Q Sym Γ : Type} (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ) :
    TrailingMachine p (OriginalPaperPreDriverPhase (OriginalPaperOrdinaryHeldControl κ Q Γ))
      (OriginalPaperParallelAction κ Γ) Sym (Fin κ → Γ) where
  firstRequest := fun tag _ xs => match tag with
    | .working state => if M.requestsCoin state.1 state.2 xs then .coin else .neither
    | .inputReady _ => .consult
  coinAfterConsult := fun _ _ _ _ => false
  consultAfterCoin := fun _ _ _ _ => false
  transition := fun tag _ fresh xs bit => match tag with
    | .working state =>
        let actual := M.transition state.1 state.2 xs bit
        let next := match actual.reply with
          | none => OriginalPaperPreDriverPhase.working (actual.control,state.2)
          | some _ => OriginalPaperPreDriverPhase.inputReady (actual.control,state.2)
        ⟨⟨next,actual.write,actual.move,actual.reply⟩,false⟩
    | .inputReady state => match fresh with
        | none => ⟨⟨.inputReady state,xs,fun _ => .stay,none⟩,false⟩
        | some act => ⟨⟨.working (state.1,some act),xs,fun _ => .stay,none⟩,true⟩

def originalPaperOrdinaryLiteralStart {p κ : Nat} {Q Sym Γ : Type}
    (initial : ReplayState p Q Sym) :
    OriginalPaperPhysicalRawState p κ (OriginalPaperOrdinaryHeldControl κ Q Γ) Sym Γ :=
  trailingInitial (originalPaperPhysicalLift (fun q => .working (q,none)) initial)

/-- Agreement with the same genuine virtual whole report, evaluated in
the literal ordinary driver, with the manuscript's shifted ordinal. -/
def OriginalPaperOrdinaryRawReferenceEvent
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ) (encode : Bool → Γ) (blank : Γ)
    (source : CommandSchedule (StoreTuple κ)) (initial : ReplayState p Q Sym)
    (d L : Nat) (stream : Nat → Bool) : Prop :=
  ∃ expected : Fin κ → Γ,
    (decode (originalVirtualStoreMachine encode blank) source (fun _ _ => false) (d+1)
      (originalVirtualStoreBlank (κ := κ) blank)).bind (fun out => scannedSymbols out.1) =
      some expected ∧
    trailingSerialLiteralAbsoluteReplyAtCap (originalPaperOrdinaryLiteralPreDriver M)
      (originalPaperCompiledPreSource encode blank source) stream (d+1) L
      (originalPaperOrdinaryLiteralStart initial) = some expected

/-- Actual finite completion at the original boundary with a bound on
genuine ordinary physical work ticks. The separate command intake is
not billed as a physical work instruction. -/
def OriginalPaperOrdinaryPhysicalWorkSuccess
    {p κ : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ) (encode : Bool → Γ) (blank : Γ)
    (source : CommandSchedule (StoreTuple κ)) (stream : Nat → Bool)
    (initial : ReplayState p Q Sym) (m offset budget : Nat) : Prop :=
  ∃ fuel finish reports,
    runTrailingSerialToReply (originalPaperOrdinaryLiteralPreDriver M)
      (originalPaperCompiledPreSource encode blank source) stream (m+1) fuel offset
      (originalPaperOrdinaryLiteralStart initial) = some (finish,reports) ∧
    originalPaperPhysicalWorkClock reports ≤ budget

private theorem paper_ordinary_driver_eq_of_fields
    {p : Nat} {Q Cmd Sym Reply : Type} {U V : TrailingMachine p Q Cmd Sym Reply}
    (request : U.firstRequest = V.firstRequest)
    (coin : U.coinAfterConsult = V.coinAfterConsult)
    (consult : U.consultAfterCoin = V.consultAfterCoin)
    (transition : U.transition = V.transition) : U = V := by
  cases U with
  | mk ur uc uq ut =>
      cases V with
      | mk vr vc vq vt =>
          change ur = vr at request
          change uc = vc at coin
          change uq = vq at consult
          change ut = vt at transition
          cases request
          cases coin
          cases consult
          cases transition
          rfl

private theorem paper_ordinary_literal_start_eq
    {p κ : Nat} {Q Sym Γ : Type} (initial : ReplayState p Q Sym) :
    originalPaperOrdinaryLiteralStart (κ := κ) (Γ := Γ) initial =
      originalPaperPhysicalRawStart
        (originalPaperOrdinaryHold (κ := κ) (Γ := Γ) none initial) := by
  unfold originalPaperOrdinaryLiteralStart originalPaperPhysicalRawStart
    originalPaperOrdinaryHold originalPaperPhysicalLift
  rfl

/-- Exact equality of controller instructions, including coin choice and
timing of the intake. The ordinary action is never reassembled from
multiple independent reports. -/
theorem original_paper_ordinary_literal_pre_driver_eq
    {p κ : Nat} {Q Sym Γ : Type} (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ) :
    originalPaperOrdinaryLiteralPreDriver M =
      originalPaperPreDriver (originalPaperOrdinaryPreProgram M) := by
  apply paper_ordinary_driver_eq_of_fields
  · funext tag prior xs
    cases tag with
    | working state =>
        obtain ⟨q,held⟩ := state
        have request : (originalPaperOrdinaryPreProgram M).asks (q,held) xs =
            M.requestsCoin q held xs :=
          (original_paper_ordinary_pre_same_work_instruction M q held xs none).1
        simp only [originalPaperOrdinaryLiteralPreDriver, originalPaperPreDriver,
          originalPaperPortCoinRequest, request]
    | inputReady state =>
        simp only [originalPaperOrdinaryLiteralPreDriver, originalPaperPreDriver]
  · simp only [originalPaperOrdinaryLiteralPreDriver, originalPaperPreDriver]
  · simp only [originalPaperOrdinaryLiteralPreDriver, originalPaperPreDriver]
  · funext tag prior fresh xs bit
    cases tag with
    | working state =>
        obtain ⟨q,held⟩ := state
        obtain ⟨_request, control, write, move, reply⟩ :=
          original_paper_ordinary_pre_same_work_instruction M q held xs bit
        simp only [originalPaperOrdinaryLiteralPreDriver, originalPaperPreDriver,
          originalPaperPreWorkLift, control, write, move, reply]
        cases (M.transition q held xs bit).reply <;> rfl
    | inputReady state =>
        obtain ⟨q,held⟩ := state
        cases fresh with
        | none =>
            simp only [originalPaperOrdinaryLiteralPreDriver, originalPaperPreDriver]
        | some action =>
            have accepted := original_paper_ordinary_pre_accept_finite_only M q held action
            simp only [originalPaperOrdinaryLiteralPreDriver, originalPaperPreDriver, accepted]

/-- The actual canonical reference event is unchanged at every finite
observational cap and the very same source and chronological bits. -/
theorem original_paper_ordinary_raw_reference_iff_normalized
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ) (encode : Bool → Γ) (blank : Γ)
    (source : CommandSchedule (StoreTuple κ)) (initial : ReplayState p Q Sym)
    (d L : Nat) (stream : Nat → Bool) :
    OriginalPaperOrdinaryRawReferenceEvent M encode blank source initial d L stream ↔
      originalPaperPhysicalRawReferenceReportABIEvent (originalPaperOrdinaryPreProgram M)
        encode blank blank source (originalPaperOrdinaryHold none initial) d L stream := by
  unfold OriginalPaperOrdinaryRawReferenceEvent originalPaperPhysicalRawReferenceReportABIEvent
  rw [original_paper_ordinary_literal_pre_driver_eq M, paper_ordinary_literal_start_eq]

/-- The finite work-success event, including noncompletion, is exactly
the ordinary one at each candidate integer budget. -/
theorem original_paper_ordinary_work_success_iff_normalized
    {p κ : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ) (encode : Bool → Γ) (blank : Γ)
    (source : CommandSchedule (StoreTuple κ)) (stream : Nat → Bool)
    (initial : ReplayState p Q Sym) (m offset budget : Nat) :
    OriginalPaperOrdinaryPhysicalWorkSuccess M encode blank source stream initial m offset budget ↔
      OriginalPaperPhysicalWorkSuccess (originalPaperOrdinaryPreProgram M) encode blank
        source stream (originalPaperOrdinaryHold none initial) m offset budget := by
  unfold OriginalPaperOrdinaryPhysicalWorkSuccess OriginalPaperPhysicalWorkSuccess
  rw [original_paper_ordinary_literal_pre_driver_eq M, paper_ordinary_literal_start_eq]

end TwoTapes.TrailingInput
