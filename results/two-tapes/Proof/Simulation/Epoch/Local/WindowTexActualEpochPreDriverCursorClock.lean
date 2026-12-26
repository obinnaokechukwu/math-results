module
public import TrailingOriginalPaperPhysicalPrePort
public import TrailingInputReportClock

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Original pre-move driver alternates genuine report emission
with a later consultation. While working, cursor equals the number
of reports; while input-ready, one actual report has been issued
but has not yet consumed its action. -/
def texEpochPreDriverCursorClock {p : Nat} {Q Cmd Sym : Type}
    (c : TrailingState p (OriginalPaperPreDriverPhase Q) Sym Cmd) : Prop :=
  c.work.header.ordinal=c.cursor+(match c.work.header.control with
    | .working _ => 0
    | .inputReady _ => 1)

/-- Every original pre-driver tick preserves this exact clock.
A genuine consultation necessarily reads the position of an
already emitted report, strictly before its report ordinal.
This is stronger than the generic trailing machine's ≤ gate. -/
theorem texEpochPreDriverActualStepCursorClock
    {p k : Nat} {Q Sym Γ : Type}
    (P : OriginalPaperPreWorkProgram p k Q Sym Γ)
    (source : CommandSchedule (OriginalPaperParallelAction k Γ)) (coins : CoinTable)
    {current next : TrailingState p (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k Γ)}
    {report : TrailingReport p (OriginalPaperParallelAction k Γ) (Fin k→Γ)}
    (clock : texEpochPreDriverCursorClock current)
    (actual : trailingStep (originalPaperPreDriver P) source coins current=some (next,report)) :
    texEpochPreDriverCursorClock next ∧
    (∀ seen,report.consulted=some seen→seen.position+1=report.ordinalBefore) := by
  let M := originalPaperPreDriver P
  obtain ⟨repCursor,repOrdinal,nextOrdinal,_,_,authentic⟩ :=
    trailing_step_preserves_report_clock M source coins actual
  let observe := fun t : TrailingState p (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k Γ) ×
      TrailingReport p (OriginalPaperParallelAction k Γ) (Fin k→Γ) =>
    (t.1.work.header.control,t.1.cursor,t.2.consulted,t.2.reply)
  have proj := congrArg (fun v=>v.map observe) actual
  cases scan : scannedSymbols current.work with
  | none => simp [trailingStep,scan] at actual
  | some xs =>
    cases phase : current.work.header.control with
    | working q =>
      cases asks : P.asks q xs <;>
        rename_i ask
      · let raw := P.workTick q xs none
        let state := match raw.reply with
          | none => OriginalPaperPreDriverPhase.working raw.control
          | some _ => OriginalPaperPreDriverPhase.inputReady raw.control
        have literal : (trailingStep M source coins current).map observe=some (state,current.cursor,none,raw.reply) := by
          simp [M,trailingStep,scan,collectTrailingSample,originalPaperPreDriver,phase,
            originalPaperPortCoinRequest,asks,originalPaperPreWorkLift,raw,state,observe,advance]
          rfl
        have eq:=Option.some.inj (literal.symm.trans proj)
        have cs : state=next.work.header.control := congrArg Prod.fst eq
        have cursorEq : current.cursor=next.cursor := congrArg (fun t=>t.2.1) eq
        have noneIn : (none : Option (LatchedInput (OriginalPaperParallelAction k Γ)))=report.consulted :=
          congrArg (fun t=>t.2.2.1) eq
        have rr : raw.reply=report.reply := congrArg (fun t=>t.2.2.2) eq
        have old : current.work.header.ordinal=current.cursor := by
          simpa [texEpochPreDriverCursorClock,phase] using clock
        refine ⟨?_,?_⟩
        · unfold texEpochPreDriverCursorClock
          rw [nextOrdinal,←cs,←cursorEq,←rr,old]
          cases hr : raw.reply <;> simp [state,hr]
        · intro seen h
          rw [←noneIn] at h
          contradiction
      · let raw := P.workTick q xs (some (coins current.work.header.ordinal current.work.header.nextCoin))
        let state := match raw.reply with
          | none => OriginalPaperPreDriverPhase.working raw.control
          | some _ => OriginalPaperPreDriverPhase.inputReady raw.control
        have literal : (trailingStep M source coins current).map observe=some (state,current.cursor,none,raw.reply) := by
          simp [M,trailingStep,scan,collectTrailingSample,originalPaperPreDriver,phase,
            originalPaperPortCoinRequest,asks,originalPaperPreWorkLift,raw,state,observe,advance]
          rfl
        have eq:=Option.some.inj (literal.symm.trans proj)
        have cs : state=next.work.header.control := congrArg Prod.fst eq
        have cursorEq : current.cursor=next.cursor := congrArg (fun t=>t.2.1) eq
        have noneIn : (none : Option (LatchedInput (OriginalPaperParallelAction k Γ)))=report.consulted :=
          congrArg (fun t=>t.2.2.1) eq
        have rr : raw.reply=report.reply := congrArg (fun t=>t.2.2.2) eq
        have old : current.work.header.ordinal=current.cursor := by
          simpa [texEpochPreDriverCursorClock,phase] using clock
        refine ⟨?_,?_⟩
        · unfold texEpochPreDriverCursorClock
          rw [nextOrdinal,←cs,←cursorEq,←rr,old]
          cases hr : raw.reply <;> simp [state,hr]
        · intro seen h
          rw [←noneIn] at h
          contradiction
    | inputReady q =>
      have old : current.work.header.ordinal=current.cursor+1 := by
        simpa [texEpochPreDriverCursorClock,phase] using clock
      cases input : checkedConsult source current.cursor current.work.header.ordinal with
      | none =>
        simp [trailingStep,scan,collectTrailingSample,originalPaperPreDriver,phase,input] at actual
      | some seen =>
        have literal : (trailingStep M source coins current).map observe=
            some (OriginalPaperPreDriverPhase.working (P.accept q seen.symbol),current.cursor+1,some seen,none) := by
          simp [M,trailingStep,scan,collectTrailingSample,originalPaperPreDriver,phase,input,observe,advance]
        have eq:=Option.some.inj (literal.symm.trans proj)
        have cs : OriginalPaperPreDriverPhase.working (P.accept q seen.symbol)=next.work.header.control :=
          congrArg Prod.fst eq
        have cursorEq : current.cursor+1=next.cursor := congrArg (fun t=>t.2.1) eq
        have rr : (none : Option (Fin k→Γ))=report.reply := congrArg (fun t=>t.2.2.2) eq
        refine ⟨?_,?_⟩
        · unfold texEpochPreDriverCursorClock
          rw [nextOrdinal,←cs,←cursorEq,←rr,old]
          rfl
        · intro tag htag
          have seenAt := (authentic tag htag).1
          rw [seenAt,repCursor,repOrdinal,old]

end TwoTapes.Physical.Preparation
