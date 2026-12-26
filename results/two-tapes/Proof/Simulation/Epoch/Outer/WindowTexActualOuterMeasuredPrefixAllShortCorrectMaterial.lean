module
public import WindowTexActualVirtualShortSourcePendingReportMaterial
public import WindowTexActualEpochCompleteRoundPhysicalPendingMaterial
public import WindowTexActualEpochNextReportDyadicHorizon

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual short-source correctness at every finite horizon T,
including T=0 and early cutoffs not covered by asymptotic rates.
The physical row prefix and virtual record are recovered from the
same actually attained dyadic prefix. -/
theorem texActualOuterMeasuredPrefixAllShortCorrectMaterial {Q Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (extended short : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (price arena paid T : Nat) (origin : Fin 2→Int)
    (start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (initial current : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g)) (trees : List ClockTree)
    (clock : texEpochPreDriverCursorClock start)
    (measured : TexActualOuterMeasuredPrefixMaterial P extended coins price arena (1+(T+1).log2) paid origin start finish rows initial current reports trees)
    (same : ∀ i<T,extended i=short i) :
    ∃ mid before after logicalMid past,
      runTrailingToReply (originalPaperPreDriver P) short coins (T+1) paid start=some (mid,before) ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) short coins before.length start=some (mid,before) ∧
      rows=before++after ∧
      mid.cursor=T ∧ mid.work.header.ordinal=T+1 ∧
      (∃ q : Q,mid.work.header.control=.inputReady q) ∧
      texActualEventIntakeCount (texActualPhysicalEventTrace before)=T ∧
      texActualEventReplyCount (texActualPhysicalEventTrace before)=T+1 ∧
      (∀ r∈before,∀ seen,r.consulted=some seen→seen.position<T) ∧
      texActualVirtualRun short T 0 initial=some (logicalMid,past) ∧
      before.filterMap TrailingReport.reply=past++[texActualVirtualPreReport logicalMid] :=by
  have cover:=(texEpochActualNextReportDyadicHorizon T).1
  have inside : start.work.header.ordinal≤T+1 ∧ T+1≤finish.work.header.ordinal:=by
    rw [measured.startOrdinal,measured.finishOrdinal]
    exact ⟨Nat.zero_le _,cover⟩
  obtain ⟨mid,before,after,cut,eq,_length,actualCut,cursor,ordinal,pending,intakes,replies,consults⟩:=
    texActualEpochCompleteRoundPhysicalPendingMaterial P extended short coins paid T clock measured.startCursor measured.startOrdinal measured.actualWork inside same
  have measured' : TexActualOuterMeasuredPrefixMaterial P extended coins price arena (1+(T+1).log2) paid origin start finish (before++after) initial current reports trees:=by
    rw [←eq]
    exact measured
  obtain ⟨logicalMid,past,virtual,values⟩:=texActualOuterPhysicalShortSourceReplyCorrectMaterial
    P extended short coins price arena (1+(T+1).log2) paid T origin start finish before after initial current reports trees measured' cover same replies
  exact ⟨mid,before,after,logicalMid,past,cut,actualCut,eq,cursor,ordinal,pending,intakes,replies,consults,virtual,values⟩

end TwoTapes.Physical.Preparation
