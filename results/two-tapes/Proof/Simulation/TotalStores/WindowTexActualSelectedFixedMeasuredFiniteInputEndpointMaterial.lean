module
public import WindowTexActualSelectedFixedProgramNoCoinMaterial
public import WindowTexActualSelectedFixedFiniteControlMaterial
public import WindowTexActualOuterLinearVisitedCellEnumerationMaterial
public import WindowTexActualOuterMeasuredFiniteInputAllPositiveRealRateAllVisitMaterial
import Mathlib.Tactic.Linarith

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Exact finite-input endpoint for the actual chosen literal split
program: its physical alphabet and driver control are fixed finite
codes and its entire paid execution is deterministic. For every
positive horizon, an attained measured dyadic prefix of this SAME
program yields the exact shorter-source pre-report cut, with the
original real rate and an explicit linear finite enumeration of all
visited physical cells. This deliberately does not assert the
unfinished recursive existence of the measured prefix. -/
theorem texActualSelectedFixedMeasuredFiniteInputEndpointMaterial {q a b k g : Nat}
    (S : Table q a b) (zero returned : Fin q) (launch : Fin (10*b^5+1))
    (high : Fin a→Bool) (blank : Fin g) (read : Fin b→Fin k→Fin g)
    (put : Fin b→(Fin k→Fin g)→(Fin k→Bool)→Fin b)
    (price arena : Nat) :
    let Q:=TexUnitSplitControl q (10*b^5+1) 1 k g
    let P:=texUnitSplitOriginalProgram S zero returned launch high (texActualEpochFixedUnitBankMaterial blank read put)
    Nonempty (OriginalPaperPreDriverPhase Q≃Fin
      (texActualFixedSplitControlWidthMaterial q (10*b^5+1) 1 k g+
        texActualFixedSplitControlWidthMaterial q (10*b^5+1) 1 k g)) ∧
    Nonempty (TexTwoTapeOriginalWord a b≃Fin (a+b)) ∧
    (∀ st xs,P.asks st xs=false) ∧
    (∀ (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins other : CoinTable)
      (paid : Nat) (start : TrailingState 2 (OriginalPaperPreDriverPhase Q)
        (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))),
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=
        texUnitOriginalRunWork (originalPaperPreDriver P) source other paid start) ∧
    ∃ C : ℝ,0≤C ∧
    ∀ (commands : List (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
      (paid : Nat) (origin : Fin 2→Int)
      (start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q)
        (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
      (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
      (initial current : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g)) (trees : List ClockTree)
      (_positive : 0<commands.length) (_clock : texEpochPreDriverCursorClock start),
      let T:=commands.length
      let extended:=texActualFiniteCommandExtensionMaterial commands (texActualFiniteParallelPaddingMaterial blank)
      let short:=texActualFiniteCommandSourceMaterial commands
      TexActualOuterMeasuredPrefixMaterial P extended coins price arena (1+(T+1).log2) paid origin start finish rows initial current reports trees →
      ∃ mid before logicalMid past,
        texActualVirtualRun short T 0 initial=some (logicalMid,past) ∧
        before.filterMap TrailingReport.reply=past++[texActualVirtualPreReport logicalMid] ∧
        runTrailingToReply (originalPaperPreDriver P) short coins (T+1) paid start=some (mid,before) ∧
        texUnitOriginalRunWork (originalPaperPreDriver P) short coins before.length start=some (mid,before) ∧
        mid.cursor=T ∧ mid.work.header.ordinal=T+1 ∧
        (∃ q : Q,mid.work.header.control=.inputReady q) ∧
        texActualEventIntakeCount (texActualPhysicalEventTrace before)=T ∧
        texActualEventReplyCount (texActualPhysicalEventTrace before)=T+1 ∧
        before.filterMap TrailingReport.reply=reports.take (T+1) ∧
        (∀ r∈before,∀ seen,r.consulted=some seen→seen.position<T) ∧
        (before.length:ℝ)≤C*originalPaperRealRoundRate (T:ℝ) ∧
        (∀ row∈before,∀ i,origin i-Int.ofNat ((4*arena)*T)≤row.workHeadsBefore i ∧
          row.workHeadsBefore i≤origin i+Int.ofNat ((4*arena)*T)) ∧
        (∀ t≤before.length,∀ here rs,texUnitOriginalRunWork (originalPaperPreDriver P) short coins t start=some (here,rs) →
          ∀ i,origin i-Int.ofNat ((2*arena)*(T+1))≤here.work.header.heads i∧
            here.work.header.heads i≤origin i+Int.ofNat ((2*arena)*(T+1))) ∧
        (∀ i,origin i-Int.ofNat ((2*arena)*(T+1))≤mid.work.header.heads i∧
          mid.work.header.heads i≤origin i+Int.ofNat ((2*arena)*(T+1))) ∧
        ∃ n : Nat,n≤(16*arena+2)*T∧∃ locate : Fin n→Cell 2,
          ∀ t≤before.length,∀ here rs,texUnitOriginalRunWork (originalPaperPreDriver P) short coins t start=some (here,rs) →
            ∀ i,∃ j,locate j=(i,here.work.header.heads i) :=by
  intro Q P
  refine ⟨⟨texActualSelectedFixedDriverControlFinEquivMaterial q b k g⟩,
    ⟨texActualSelectedFixedTapeWordFinEquivMaterial a b⟩,?_,?_,?_⟩
  · exact texActualSelectedFixedSplitProgramNeverAsksCoinMaterial S zero returned launch high blank read put
  · exact texActualSelectedFixedProgramWorkCoinIndependentMaterial S zero returned launch high blank read put
  · obtain ⟨E,A,hE,hA,allPositive⟩:=texActualOuterMeasuredFiniteInputAllPositiveRealRateAllVisitMaterial k g price arena
    refine ⟨E+12*A,by linarith,?_⟩
    intro commands coins paid origin start finish rows initial current reports trees positive clock T extended short measured
    obtain ⟨mid,before,logicalMid,past,virtual,written,cut,actualCut,cursor,ordinal,pending,intakes,replies,
      values,consults,rate,space,visits,finalSpace⟩:=
      allPositive P commands blank coins paid origin start finish rows initial current reports trees positive clock measured
    obtain ⟨n,count,locate,cover⟩:=texActualOuterLinearVisitedCellEnumerationMaterial arena T positive origin
    refine ⟨mid,before,logicalMid,past,virtual,written,cut,actualCut,cursor,ordinal,pending,intakes,replies,
      values,consults,rate,space,visits,finalSpace,n,count,locate,?_⟩
    intro t ht here rs actual i
    have fence:=visits t ht here rs actual i
    exact cover i (here.work.header.heads i) fence.1 fence.2

end TwoTapes.Physical.Preparation
