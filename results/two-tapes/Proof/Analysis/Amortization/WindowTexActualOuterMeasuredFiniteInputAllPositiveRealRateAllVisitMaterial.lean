module
public import WindowTexActualOuterEpochInvoiceListRangeMaterial
public import WindowTexActualEpochCompleteRoundPhysicalPendingMaterial
public import WindowTexActualEpochNextReportDyadicHorizon
public import UpperPhysicalConcreteActualDyadicNormalizedLedger
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
public import WindowTexActualPhysicalCutReplyValuesMaterial
public import WindowTexActualEpochShiftedUpperLedger
public import WindowTexActualEpochNextReportRate
import Mathlib.Tactic.Linarith
public import WindowTexActualVirtualShortSourcePendingReportMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualOuterShortCutAllVisitSpaceMaterial
public import WindowTexActualFiniteCommandExtensionMaterial
public import WindowTexActualOuterMeasuredFiniteInputCorrectMaterial
public import WindowTexActualOuterMeasuredEarlyPrefixPaidCapMaterial
public import WindowTexActualOuterPositiveSmallRealRateOneMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Non-real-log portion of original Section 6: use the actual
finite completed dyadic prefix and its finite elected trees,
cut it at the actual T+1 reply on the short source, and derive
the original normalized ledger and O(T) physical space. No
future tree, long source prefix or logical trace is presumed.
The later real logarithm comparison is a separate scalar. -/
theorem texActualOuterMeasuredPrefixNormalizedShortCutMaterial (k g price arena : Nat) :
    ∃ E A : ℝ,0≤E∧0≤A∧
    ∀ {Q Sym : Type}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (extended short : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (paid T : Nat) (origin : Fin 2→Int)
    (start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (initial current : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g)) (trees : List ClockTree)
    (_large : 4≤T) (_clock : texEpochPreDriverCursorClock start)
    (_measuredPrefix : TexActualOuterMeasuredPrefixMaterial P extended coins price arena (1+(T+1).log2) paid origin start finish rows initial current reports trees)
    (_samePrefix : ∀ i<T,extended i=short i),
    let U:=T+1
    let s:=U.log2
    ∃ mid before after,
      runTrailingToReply (originalPaperPreDriver P) short coins (T+1) paid start=some (mid,before) ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) short coins before.length start=some (mid,before) ∧
      rows=before++after ∧
      mid.cursor=T ∧ mid.work.header.ordinal=T+1 ∧
      (∃ q : Q,mid.work.header.control=.inputReady q) ∧
      texActualEventIntakeCount (texActualPhysicalEventTrace before)=T ∧
      texActualEventReplyCount (texActualPhysicalEventTrace before)=T+1 ∧
      (∀ r∈before,∀ seen,r.consulted=some seen→seen.position<T) ∧
      (Nat.log 2 s:ℝ)*(before.length:ℝ)≤(Nat.log 2 s:ℝ)*E+A*(U:ℝ)*(s:ℝ) ∧
      (∀ row∈before,∀ i,origin i-Int.ofNat ((4*arena)*T)≤row.workHeadsBefore i∧
        row.workHeadsBefore i≤origin i+Int.ofNat ((4*arena)*T)) :=by
  obtain ⟨J,E,A,_cut,hE,hA,ledgerProof⟩:=texConcreteActualDyadicNormalizedLedger k g price
  refine ⟨E,A,hE,hA,?_⟩
  intro Q Sym P extended short coins paid T origin start finish rows initial current reports trees _large _clock _measuredPrefix _samePrefix U s
  obtain ⟨cover,lo,scale⟩:=texEpochActualNextReportDyadicHorizon T
  let f:=texActualOuterFiniteTreeAtMaterial trees
  have date (j : Nat) (hj : j≤s) : j<trees.length:=by
    rw [_measuredPrefix.treeCount,Nat.add_comm]
    exact Nat.lt_succ_of_le (show j≤(T+1).log2 from hj)
  have cert (j : Nat) (hj : j≤s) : ClockTree.TexActualExponentCertificate extended (epochTotal j) price j 0 (f j):=by
    have hDate : j<1+(T+1).log2:=by
      rw [Nat.add_comm]
      exact Nat.lt_succ_of_le (show j≤(T+1).log2 from hj)
    exact _measuredPrefix.treeCert j hDate _ (texActualOuterFiniteTreeAtAgreementMaterial trees j (date j hj))
  let cost:=texConcreteEpochWholeCost price f
  let total:=(Finset.range (1+s)).sum (fun j=>(cost j:ℝ))
  let early:=(Finset.range (1+s)).sum (fun j=>if j<J then (cost j:ℝ) else 0)
  obtain ⟨ledger,earlyBound⟩:=ledgerProof s U extended f lo cert
  rw [show s+1=1+s by omega] at ledger earlyBound
  have inside : start.work.header.ordinal≤T+1 ∧ T+1≤finish.work.header.ordinal:=by
    rw [_measuredPrefix.startOrdinal,_measuredPrefix.finishOrdinal]
    exact ⟨Nat.zero_le _,cover⟩
  obtain ⟨mid,before,after,cut,eq,length,actualCut,cursor,ordinal,pending,intakes,replies,consults⟩:=
    texActualEpochCompleteRoundPhysicalPendingMaterial P extended short coins paid T _clock _measuredPrefix.startCursor _measuredPrefix.startOrdinal _measuredPrefix.actualWork inside _samePrefix
  have invoice:=_measuredPrefix.charged
  rw [texActualOuterEpochInvoiceListRangeMaterial,_measuredPrefix.treeCount] at invoice
  have paidBound : (paid:ℝ)≤total:=by
    have h : (paid:ℝ)≤(((Finset.range (1+s)).sum cost:Nat):ℝ):=Nat.cast_le.mpr invoice
    simpa only [Nat.cast_sum] using h
  have beforeBound : (before.length:ℝ)≤total:=(Nat.cast_le.mpr length).trans paidBound
  have logNN : 0≤(Nat.log 2 s:ℝ):=Nat.cast_nonneg _
  have norm : (Nat.log 2 s:ℝ)*(before.length:ℝ)≤(Nat.log 2 s:ℝ)*E+A*(U:ℝ)*(s:ℝ):=calc
    _≤(Nat.log 2 s:ℝ)*total:=mul_le_mul_of_nonneg_left beforeBound logNN
    _≤(Nat.log 2 s:ℝ)*early+A*(U:ℝ)*(s:ℝ):=ledger
    _≤(Nat.log 2 s:ℝ)*E+A*(U:ℝ)*(s:ℝ):=add_le_add (mul_le_mul_of_nonneg_left earlyBound logNN) le_rfl
  have spaceScale : arena*2^(1+s)≤(4*arena)*T := calc
    _≤arena*(2*(T+1)):=Nat.mul_le_mul_left arena scale
    _≤arena*(2*(2*T)):=Nat.mul_le_mul_left arena (Nat.mul_le_mul_left 2 (by omega))
    _=_:=by ring
  have w : Int.ofNat (arena*2^(1+s))≤Int.ofNat ((4*arena)*T):=Int.ofNat_le.mpr spaceScale
  refine ⟨mid,before,after,cut,actualCut,eq,cursor,ordinal,pending,intakes,replies,consults,norm,?_⟩
  intro row present i
  have insideRows : row∈rows:=by rw [eq]; exact List.mem_append.mpr (Or.inl present)
  have h:=_measuredPrefix.reportFence row insideRows i
  change origin i-Int.ofNat (arena*2^(1+s))≤row.workHeadsBefore i∧
    row.workHeadsBefore i≤origin i+Int.ofNat (arena*2^(1+s)) at h
  omega

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Exact original Section 6 real-log handoff, isolated from the
physical epoch proof and the finite normalized ledger. The one
actual completed measured prefix gives the actual short-source
cut and its report values; price is the actual enlarged-program
price, independent of the logical k. No future execution is
postulated and no logical output is replaced. -/
theorem texActualOuterMeasuredPrefixOriginalRealRateMaterial (k g price arena : Nat) :
    ∃ E A : ℝ,0≤E∧0≤A∧
    ∀ {Q Sym : Type}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (extended short : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (paid T : Nat) (origin : Fin 2→Int)
    (start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (initial current : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g)) (trees : List ClockTree)
    (_large : 4≤T) (_clock : texEpochPreDriverCursorClock start)
    (_measuredPrefix : TexActualOuterMeasuredPrefixMaterial P extended coins price arena (1+(T+1).log2) paid origin start finish rows initial current reports trees)
    (_samePrefix : ∀ i<T,extended i=short i),
    ∃ mid before,
      runTrailingToReply (originalPaperPreDriver P) short coins (T+1) paid start=some (mid,before) ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) short coins before.length start=some (mid,before) ∧
      mid.cursor=T ∧ mid.work.header.ordinal=T+1 ∧
      (∃ q : Q,mid.work.header.control=.inputReady q) ∧
      texActualEventIntakeCount (texActualPhysicalEventTrace before)=T ∧
      texActualEventReplyCount (texActualPhysicalEventTrace before)=T+1 ∧
      before.filterMap TrailingReport.reply=reports.take (T+1) ∧
      (∀ r∈before,∀ seen,r.consulted=some seen→seen.position<T) ∧
      (before.length:ℝ)≤(E+12*A)*originalPaperRealRoundRate (T:ℝ) ∧
      (∀ row∈before,∀ i,origin i-Int.ofNat ((4*arena)*T)≤row.workHeadsBefore i∧
        row.workHeadsBefore i≤origin i+Int.ofNat ((4*arena)*T)) :=by
  obtain ⟨E,A,hE,hA,normalized⟩:=texActualOuterMeasuredPrefixNormalizedShortCutMaterial k g price arena
  refine ⟨E,A,hE,hA,?_⟩
  intro Q Sym P extended short coins paid T origin start finish rows initial current reports trees _large _clock _measuredPrefix _samePrefix
  obtain ⟨mid,before,after,cut,actualCut,eq,cursor,ordinal,pending,intakes,replies,consults,norm,space⟩:=
    normalized P extended short coins paid T origin start finish rows initial current reports trees _large _clock _measuredPrefix _samePrefix
  let U:=T+1
  have normU : (Nat.log 2 U.log2:ℝ)*(before.length:ℝ)≤
      (Nat.log 2 U.log2:ℝ)*E+A*(U:ℝ)*(U.log2:ℝ):=norm
  have upperU:=texEpochNormalizedLedgerToRealRate U (by omega) (before.length:ℝ) E A hA normU
  have Tlarge : (4:ℝ)≤T := Nat.cast_le.mpr _large
  have next:=texEpochNextReportRate (T:ℝ) (by linarith)
  have shift : (U:ℝ)=(T:ℝ)+1:=by
    change ((T+1:Nat):ℝ)=(T:ℝ)+1
    rw [Nat.cast_add,Nat.cast_one]
  have rateShift : originalPaperRealRoundRate (U:ℝ)≤4*originalPaperRealRoundRate (T:ℝ):=by
    rw [shift]
    exact next
  have weighted : 3*A*originalPaperRealRoundRate (U:ℝ)≤12*A*originalPaperRealRoundRate (T:ℝ) :=calc
    _≤3*A*(4*originalPaperRealRoundRate (T:ℝ)):=mul_le_mul_of_nonneg_left rateShift (mul_nonneg (by linarith : (0:ℝ)≤3) hA)
    _=_:=by ring
  have rateLower:=texEpochRealRateAbsorbsEarly T _large
  have rateOne : 1≤originalPaperRealRoundRate (T:ℝ):=by linarith
  have earlyAbs : E≤E*originalPaperRealRoundRate (T:ℝ):=by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left rateOne hE
  have paidBound : (before.length:ℝ)≤(E+12*A)*originalPaperRealRoundRate (T:ℝ):=calc
    _≤E+3*A*originalPaperRealRoundRate (U:ℝ):=upperU
    _≤E*originalPaperRealRoundRate (T:ℝ)+12*A*originalPaperRealRoundRate (T:ℝ):=add_le_add earlyAbs weighted
    _=_:=by ring
  have actualEvents:=_measuredPrefix.actualEvents
  rw [eq] at actualEvents
  have values:=texActualPhysicalCutReplyValuesMaterial extended 0 reports before after T actualEvents replies
  exact ⟨mid,before,cut,actualCut,cursor,ordinal,pending,intakes,replies,values,consults,paidBound,space⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Exact real-log rate, physical space and source-correct replies
of one attained finite measured prefix. The short source's final
report is read from its actual virtual T-command endpoint. This is
conditional only on the genuine completed same-program prefix,
not an existence theorem for the remaining recursive root. -/
theorem texActualOuterMeasuredPrefixOriginalRealRateCorrectMaterial (k g price arena : Nat) :
    ∃ E A : ℝ,0≤E∧0≤A∧
    ∀ {Q Sym : Type}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (extended short : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (paid T : Nat) (origin : Fin 2→Int)
    (start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (initial current : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g)) (trees : List ClockTree)
    (_large : 4≤T) (_clock : texEpochPreDriverCursorClock start)
    (_measuredPrefix : TexActualOuterMeasuredPrefixMaterial P extended coins price arena (1+(T+1).log2) paid origin start finish rows initial current reports trees)
    (_samePrefix : ∀ i<T,extended i=short i),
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
      (before.length:ℝ)≤(E+12*A)*originalPaperRealRoundRate (T:ℝ) ∧
      (∀ row∈before,∀ i,origin i-Int.ofNat ((4*arena)*T)≤row.workHeadsBefore i∧
        row.workHeadsBefore i≤origin i+Int.ofNat ((4*arena)*T)) :=by
  obtain ⟨E,A,hE,hA,realBound⟩:=texActualOuterMeasuredPrefixOriginalRealRateMaterial k g price arena
  refine ⟨E,A,hE,hA,?_⟩
  intro Q Sym P extended short coins paid T origin start finish rows initial current reports trees _large _clock _measuredPrefix _samePrefix
  obtain ⟨mid,before,cut,actualCut,cursor,ordinal,pending,intakes,replies,values,consults,rate,space⟩:=
    realBound P extended short coins paid T origin start finish rows initial current reports trees _large _clock _measuredPrefix _samePrefix
  have cover:=(texEpochActualNextReportDyadicHorizon T).1
  obtain ⟨logicalMid,past,virtual,written⟩:=texActualVirtualShortSourcePendingReportMaterial extended short
    (epochTotal (1+(T+1).log2)) T initial current reports _measuredPrefix.actualVirtual cover _samePrefix
  exact ⟨mid,before,logicalMid,past,virtual,values.trans written,cut,actualCut,cursor,ordinal,pending,intakes,replies,values,consults,rate,space⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Exact original real-log rate, correct short-source replies
and every physically visited head, including the final pending
state, all from one attained measured dyadic prefix. The
remaining actual recursive existence theorem is independent. -/
theorem texActualOuterMeasuredRealRateAllVisitCorrectMaterial (k g price arena : Nat) :
    ∃ E A : ℝ,0≤E∧0≤A∧
    ∀ {Q Sym : Type}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (extended short : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (paid T : Nat) (origin : Fin 2→Int)
    (start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (initial current : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g)) (trees : List ClockTree)
    (_large : 4≤T) (_clock : texEpochPreDriverCursorClock start)
    (_measuredPrefix : TexActualOuterMeasuredPrefixMaterial P extended coins price arena (1+(T+1).log2) paid origin start finish rows initial current reports trees)
    (_samePrefix : ∀ i<T,extended i=short i),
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
      (before.length:ℝ)≤(E+12*A)*originalPaperRealRoundRate (T:ℝ) ∧
      (∀ row∈before,∀ i,origin i-Int.ofNat ((4*arena)*T)≤row.workHeadsBefore i∧
        row.workHeadsBefore i≤origin i+Int.ofNat ((4*arena)*T))  ∧
      (∀ t≤before.length,∀ here rs,texUnitOriginalRunWork (originalPaperPreDriver P) short coins t start=some (here,rs) →
        ∀ i,origin i-Int.ofNat ((2*arena)*(T+1))≤here.work.header.heads i∧
          here.work.header.heads i≤origin i+Int.ofNat ((2*arena)*(T+1))) ∧
      (∀ i,origin i-Int.ofNat ((2*arena)*(T+1))≤mid.work.header.heads i∧
        mid.work.header.heads i≤origin i+Int.ofNat ((2*arena)*(T+1))) :=by
  obtain ⟨E,A,hE,hA,correct⟩:=texActualOuterMeasuredPrefixOriginalRealRateCorrectMaterial k g price arena
  refine ⟨E,A,hE,hA,?_⟩
  intro Q Sym P extended short coins paid T origin start finish rows initial current reports trees large clock measured same
  obtain ⟨mid,before,logicalMid,past,virtual,shortValues,cut,actualCut,cursor,ordinal,pending,intakes,replies,values,consults,rate,space⟩:=
    correct P extended short coins paid T origin start finish rows initial current reports trees large clock measured same
  have allVisits:=texActualOuterShortCutAllVisitSpaceMaterial P extended short coins price arena paid T origin
    start finish mid rows before initial current reports trees measured same cut consults
  exact ⟨mid,before,logicalMid,past,virtual,shortValues,cut,actualCut,cursor,ordinal,pending,intakes,replies,values,consults,rate,space,allVisits.1,allVisits.2⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The finite actual input list itself determines the short
source and a legal total auxiliary extension. The original
real-log rate, every physically visited head and T+1 correct
reports follow from an actual attained dyadic prefix on that
extension; no separate source-agreement or virtual-trace
premise is needed. Actual recursive existence remains separate. -/
theorem texActualOuterMeasuredFiniteInputRealRateAllVisitMaterial (k g price arena : Nat) :
    ∃ E A : ℝ,0≤E∧0≤A∧
    ∀ {Q Sym : Type}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (commands : List (OriginalPaperParallelAction k (Fin g))) (blank : Fin g) (coins : CoinTable)
    (paid : Nat) (origin : Fin 2→Int)
    (start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (initial current : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g)) (trees : List ClockTree)
    (_large : 4≤commands.length) (_clock : texEpochPreDriverCursorClock start),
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
      (before.length:ℝ)≤(E+12*A)*originalPaperRealRoundRate (T:ℝ) ∧
      (∀ row∈before,∀ i,origin i-Int.ofNat ((4*arena)*T)≤row.workHeadsBefore i∧
        row.workHeadsBefore i≤origin i+Int.ofNat ((4*arena)*T))  ∧
      (∀ t≤before.length,∀ here rs,texUnitOriginalRunWork (originalPaperPreDriver P) short coins t start=some (here,rs) →
        ∀ i,origin i-Int.ofNat ((2*arena)*(T+1))≤here.work.header.heads i∧
          here.work.header.heads i≤origin i+Int.ofNat ((2*arena)*(T+1))) ∧
      (∀ i,origin i-Int.ofNat ((2*arena)*(T+1))≤mid.work.header.heads i∧
        mid.work.header.heads i≤origin i+Int.ofNat ((2*arena)*(T+1))) :=by
  obtain ⟨E,A,hE,hA,correct⟩:=texActualOuterMeasuredRealRateAllVisitCorrectMaterial k g price arena
  refine ⟨E,A,hE,hA,?_⟩
  intro Q Sym P commands blank coins paid origin start finish rows initial current reports trees large clock T extended short measured
  have same : ∀ i<T,extended i=short i:=
    (texActualFiniteCommandExtensionAgreementMaterial commands (texActualFiniteParallelPaddingMaterial blank)).1
  exact correct P extended short coins paid T origin start finish rows initial current reports trees large clock measured same

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual finite-input real-log and all-visited-space endpoint for every positive horizon. The ordinary eventual rate theorem handles T≥4. At T=1,2,3 the same actual attained dyadic prefix has at most three chronological certified roots, whose uniform finite cap is absorbed in the same literal shifted rate. The proof consumes the actual measured prefix and does not assert recursive existence. -/
theorem texActualOuterMeasuredFiniteInputAllPositiveRealRateAllVisitMaterial (k g price arena : Nat) :
    ∃ E A : ℝ,0≤E∧0≤A∧
    ∀ {Q Sym : Type}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (commands : List (OriginalPaperParallelAction k (Fin g))) (blank : Fin g) (coins : CoinTable)
    (paid : Nat) (origin : Fin 2→Int)
    (start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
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
      (before.length:ℝ)≤(E+12*A)*originalPaperRealRoundRate (T:ℝ) ∧
      (∀ row∈before,∀ i,origin i-Int.ofNat ((4*arena)*T)≤row.workHeadsBefore i∧
        row.workHeadsBefore i≤origin i+Int.ofNat ((4*arena)*T))  ∧
      (∀ t≤before.length,∀ here rs,texUnitOriginalRunWork (originalPaperPreDriver P) short coins t start=some (here,rs) →
        ∀ i,origin i-Int.ofNat ((2*arena)*(T+1))≤here.work.header.heads i∧
          here.work.header.heads i≤origin i+Int.ofNat ((2*arena)*(T+1))) ∧
      (∀ i,origin i-Int.ofNat ((2*arena)*(T+1))≤mid.work.header.heads i∧
        mid.work.header.heads i≤origin i+Int.ofNat ((2*arena)*(T+1))) :=by
  obtain ⟨E,A,hE,hA,largeProof⟩:=texActualOuterMeasuredFiniteInputRealRateAllVisitMaterial k g price arena
  let C0 : Nat:=3*(16+13+price+texConcreteEarlyEpochRootCap price 2+price*4)
  let B : ℝ:=(C0:ℝ)
  have hB : 0≤B:=Nat.cast_nonneg _
  refine ⟨E+B,A,add_nonneg hE hB,hA,?_⟩
  intro Q Sym P commands blank coins paid origin start finish rows initial current reports trees positive clock T extended short measured
  by_cases large : 4≤T
  · obtain ⟨mid,before,logicalMid,past,virtual,written,cut,actualCut,cursor,ordinal,pending,intakes,replies,
      values,consults,rate,space,visits,finalSpace⟩:=
      largeProof P commands blank coins paid origin start finish rows initial current reports trees large clock measured
    have fnon : 0≤originalPaperRealRoundRate (T:ℝ) :=by
      have h:=texEpochRealRateAbsorbsEarly T large
      have tNonneg : (0:ℝ)≤T:=Nat.cast_nonneg _
      linarith
    have rate' : (before.length:ℝ)≤(E+B+12*A)*originalPaperRealRoundRate (T:ℝ) :=
      rate.trans (mul_le_mul_of_nonneg_right (by linarith) fnon)
    exact ⟨mid,before,logicalMid,past,virtual,written,cut,actualCut,cursor,ordinal,pending,intakes,replies,values,consults,rate',space,visits,finalSpace⟩
  · have small : T≤3:=by omega
    have sCap : 1+(T+1).log2≤3:=by
      have which : T=1 ∨ T=2 ∨ T=3:=by omega
      rcases which with h|h|h <;> rw [h] <;> decide
    have bound:=texActualOuterMeasuredEarlyPrefixPaidCapMaterial P extended coins price arena
      (1+(T+1).log2) paid origin start finish rows initial current reports trees sCap measured
    obtain ⟨mid,before,after,logicalMid,past,cut,actualCut,eq,cursor,ordinal,pending,intakes,replies,consults,virtual,written⟩:=
      texActualOuterMeasuredFiniteInputCorrectMaterial P commands blank coins price arena paid origin start finish
        rows initial current reports trees clock measured
    have same : ∀ i<T,extended i=short i:=
      (texActualFiniteCommandExtensionAgreementMaterial commands (texActualFiniteParallelPaddingMaterial blank)).1
    obtain ⟨_,length,_⟩:=texEpochFirstReplyCutExactWorkAndOrdinal (originalPaperPreDriver P) short coins (T+1) paid cut
    have cost : (before.length:ℝ)≤B:=Nat.cast_le.mpr (Nat.le_trans length bound)
    have oneT : (1:ℝ)≤(T:ℝ):=by
      simpa only [Nat.cast_one] using (Nat.cast_le.mpr (show 1≤T by omega) : ((1:Nat):ℝ)≤(T:ℝ))
    have rateOne:=texActualOuterPositiveSmallRealRateOneMaterial (T:ℝ)
      oneT (Nat.cast_le.mpr small)
    have coeffNonneg : 0≤E+B+12*A:=by linarith
    have rate : (before.length:ℝ)≤(E+B+12*A)*originalPaperRealRoundRate (T:ℝ):=calc
      _≤B:=cost
      _≤E+B+12*A:=by linarith
      _≤(E+B+12*A)*originalPaperRealRoundRate (T:ℝ):=by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left rateOne coeffNonneg
    have events:=measured.actualEvents
    rw [eq] at events
    have values:=texActualPhysicalCutReplyValuesMaterial extended 0 reports before after T events replies
    have allVisit:=texActualOuterShortCutAllVisitSpaceMaterial P extended short coins price arena paid T origin
      start finish mid rows before initial current reports trees measured same cut consults
    have scale:=(texEpochActualNextReportDyadicHorizon T).2.2
    have arenaScale : arena*2^(1+(T+1).log2)≤(4*arena)*T:=calc
      _≤arena*(2*(T+1)):=Nat.mul_le_mul_left arena scale
      _=(2*arena)*(T+1):=by ring
      _≤(2*arena)*(2*T):=Nat.mul_le_mul_left _ (by omega)
      _=(4*arena)*T:=by ring
    have cast : Int.ofNat (arena*2^(1+(T+1).log2))≤Int.ofNat ((4*arena)*T):=Int.ofNat_le.mpr arenaScale
    have space : ∀ row∈before,∀ i,origin i-Int.ofNat ((4*arena)*T)≤row.workHeadsBefore i ∧
        row.workHeadsBefore i≤origin i+Int.ofNat ((4*arena)*T):=by
      intro row member i
      have present : row∈rows:=by rw [eq]; exact List.mem_append.mpr (Or.inl member)
      have fence:=measured.reportFence row present i
      change origin i-Int.ofNat (arena*2^(1+(T+1).log2))≤row.workHeadsBefore i ∧
        row.workHeadsBefore i≤origin i+Int.ofNat (arena*2^(1+(T+1).log2)) at fence
      omega
    exact ⟨mid,before,logicalMid,past,virtual,written,cut,actualCut,cursor,ordinal,pending,intakes,replies,values,consults,rate,space,allVisit.1,allVisit.2⟩

end TwoTapes.Physical.Preparation
