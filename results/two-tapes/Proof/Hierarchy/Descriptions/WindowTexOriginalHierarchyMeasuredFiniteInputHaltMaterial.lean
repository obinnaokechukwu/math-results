module
public import WindowTexOriginalHierarchyInternalizedActualWorkMaterial
public import WindowTexOriginalHierarchyOrdinaryFiniteReferenceMaterial
public import WindowTexOriginalHierarchyActualReportIndexMaterial
public import WindowTexActualRunWorkReplaysConsultedSourceMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Exact ordinary compiled halt from the actual short-source
online first-report cut. The finite reference commands are those
of the same actual ordinary source machine. Its true virtual run
and complete chronological reports identify every actual row's
reply at the correct ordinal. All real consultations are within
the T input commands, allowing the exact original Work replay to
the mathematical ordinary reference source. The ordinary
internalized physical table then replays those PAID instructions,
with no external input, extra command tape or new execution.

At the final reported ordinary virtual halt, the same measured
physical tape/heads and true Boolean verdict are reached by the
fixed ordinary compiled table. The existence of a physical online
prefix is not asserted by this coupling lemma. -/
theorem texHierarchyMeasuredFiniteInputHaltMaterial {Q R Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k R (Fin g)) (answer : R→Option Bool)
    (initial : TexHierarchyOrdinaryConfigurationMaterial k R (Fin g)) (blank : Sym) (coins : CoinTable)
    (T paid : Nat) (b : Bool)
    (start mid : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (logicalMid : TexActualVirtualRecordMaterial k g) (past : List (Fin k→Fin g))
    (noCoin : ∀ q xs,P.asks q xs=false)
    (haltBefore : ∀ j<T,answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) j initial).state=none)
    (haltAt : answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) T initial).state=some b)
    (clock : texEpochPreDriverCursorClock start) (startOrdinal : start.work.header.ordinal=0)
    (cursor : mid.cursor=T) (q : Q) (mode : mid.work.header.control=.inputReady q):
    let commands:=texHierarchyOrdinaryFiniteCommandsMaterial V initial T
    let short:=texActualFiniteCommandSourceMaterial commands
    runTrailingToReply (originalPaperPreDriver P) short coins (T+1) paid start=some (mid,rows) →
    texActualVirtualRun short T 0 (texHierarchyOrdinaryVirtualRecordMaterial initial)=some (logicalMid,past) →
    rows.filterMap TrailingReport.reply=past++[texActualVirtualPreReport logicalMid] →
    (∀ row∈rows,∀ seen,row.consulted=some seen→seen.position<T) →
    ∃ final : TexHierarchyOrdinaryConfigurationMaterial 2 (TexHierarchyInternalizedControlMaterial Q R k g) Sym,
      texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyInternalizedTableMaterial P V answer))
        rows.length (texHierarchyInternalizedConfigurationMaterial V answer initial blank start)=final ∧
      final.state=.halted b ∧ final.heads=mid.work.header.heads ∧
      final.tape=(fun z=>(mid.work.tape z).getD blank) :=by
  intro commands short cut virtual written consults
  let source:=texHierarchyOrdinaryVirtualScheduleMaterial V initial
  let M:=originalPaperPreDriver P
  let hist:=texHierarchyOrdinaryReportHistoryMaterial V initial
  let endRecord:=texHierarchyOrdinaryVirtualRecordMaterial (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) T initial)
  have reference : texActualVirtualRun short T 0 (texHierarchyOrdinaryVirtualRecordMaterial initial)=
      some (endRecord,hist T 0):=texHierarchyOrdinaryFiniteReferenceRunMaterial V initial T
  have exactRef:=Option.some.inj (virtual.symm.trans reference)
  have logicalEq : logicalMid=endRecord:=congrArg Prod.fst exactRef
  have pastEq : past=hist T 0:=congrArg Prod.snd exactRef
  have history : rows.filterMap TrailingReport.reply=hist (T+1) 0:=by
    rw [written,pastEq,logicalEq]
    change hist T 0++[texActualVirtualPreReport (texHierarchyOrdinaryVirtualRecordMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) T initial))]=_
    rw [texHierarchyOrdinaryVirtualPreReportMaterial]
    simpa only [hist,Nat.zero_add] using texHierarchyOrdinaryReportHistorySnocMaterial V initial T 0
  have observed:=trailing_observed_reply_cut_clock M short coins (T+1) paid cut
  have bounded : ∀ row∈rows,row.ordinalBefore<T+1:=fun row mem=>(observed.2.2 row mem).2.1
  have truth : ∀ row∈rows,∀ r,row.reply=some r→
      r=texHierarchyOrdinaryScanMaterial (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) row.ordinalBefore initial):=by
    intro row member r emitted
    have atIndex:=texHierarchyActualReportIndexMaterial M short coins (T+1) paid cut row member r emitted
    rw [history,startOrdinal,Nat.sub_zero] at atIndex
    have ref:=texHierarchyOrdinaryReportHistoryAtMaterial V initial (T+1) 0 row.ordinalBefore (bounded row member)
    have eq : r=texHierarchyOrdinaryScanMaterial
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) (0+row.ordinalBefore) initial):=
      Option.some.inj (atIndex.symm.trans ref)
    simpa only [Nat.zero_add] using eq
  have realWork:=(texEpochFirstReplyCutExactWorkAndOrdinal M short coins (T+1) paid cut).2.2
  have sameWork:=texActualRunWorkReplaysConsultedSourceMaterial M short source coins rows.length realWork
    (fun row mem seen h=>texHierarchyOrdinaryFiniteCommandsAgreementMaterial V initial T seen.position (consults row mem seen h))
  have sameRun:=texHierarchyInternalizedActualWorkMaterial P V answer initial blank coins T rows.length start mid rows
    noCoin haltBefore clock sameWork bounded truth
  let final:=texHierarchyInternalizedConfigurationMaterial V answer initial blank mid
  refine ⟨final,sameRun,?_,rfl,rfl⟩
  change texHierarchyInternalizedPhaseMaterial V answer initial mid.cursor mid.work.header.control=.halted b
  rw [cursor,mode]
  change (match answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) T initial).state with
    | some v=>TexHierarchyInternalizedControlMaterial.halted v
    | none=>
      let curr:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) T initial
      let row:=V curr.state (texHierarchyOrdinaryScanMaterial curr)
      .accepting q row.state (texHierarchyOrdinaryParallelActionMaterial row))=.halted b
  rw [haltAt]

end TwoTapes.Physical.Preparation
