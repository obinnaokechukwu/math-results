module
public import WindowTexActualRunWorkReportHeadFenceMaterial
public import WindowTexActualRunWorkPrefixJoinMaterial
public import WindowTexActualOriginalRunEventClocksMaterial
public import WindowTexActualVirtualRunBlockMaterial
public import WindowTexActualRecursiveI4EndpointReceiptMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual chronological charge for the finite source prefix:
cold16 + unit13 + fixed allowance at epoch0, and only the
actual root tree time plus measured boundary price thereafter. -/
def texActualOuterEpochChargeMaterial (price s : Nat) (tree : ClockTree) : Nat :=
  if s=0 then 16+13+price else tree.elapsed+price*2^s

/-- A *completed* actual epoch. The proof fields attest one
already measured Work on the same program/source/coins, its
real virtual interval and events, measured report space and
actual elected root tree. There is no field postulating a
future epoch or abstract recursive execution. -/
structure TexActualOuterMeasuredEpochBlockMaterial {Q Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (price s paid : Nat)
    (start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (input output : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g))
    (tree : ClockTree) (fence : (Fin 2→Int)→Prop) : Prop where
  actualWork : texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=some (finish,rows)
  actualVirtual : texActualVirtualRun source (2^s) (epochTotal s) input=some (output,reports)
  actualEvents : texActualExpectedEvents source (epochTotal s) reports=some (texActualPhysicalEventTrace rows)
  startCursor : start.cursor=epochTotal s
  startOrdinal : start.work.header.ordinal=epochTotal s
  finishCursor : finish.cursor=epochTotal (s+1)
  finishOrdinal : finish.work.header.ordinal=epochTotal (s+1)
  prefixFence : ∀ t≤paid,∀ here before,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (here,before) →
    fence here.work.header.heads
  reportFence : ∀ row∈rows,fence row.workHeadsBefore
  charged : paid≤texActualOuterEpochChargeMaterial price s tree
  rootCertificate : ClockTree.TexActualExponentCertificate source (epochTotal s) price s 0 tree

/-- Join the exact three actual physical phases. The returned
root tree is the service's own clock, while opening and closing
emit no events. This is the real one-epoch splice and clock bill,
not a hypothesis that future epochs can be simulated. -/
theorem texActualOuterMeasuredEpochBlockOfThreePhasesMaterial {Q Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (price s openPaid servicePaid closePaid : Nat)
    (start opened returned finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (openRows serviceRows closeRows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (input output : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g))
    (tree : ClockTree) (fence : (Fin 2→Int)→Prop)
    (openWork : texUnitOriginalRunWork (originalPaperPreDriver P) source coins openPaid start=some (opened,openRows))
    (serviceWork : texUnitOriginalRunWork (originalPaperPreDriver P) source coins servicePaid opened=some (returned,serviceRows))
    (closeWork : texUnitOriginalRunWork (originalPaperPreDriver P) source coins closePaid returned=some (finish,closeRows))
    (openQuiet : texActualPhysicalEventTrace openRows=[])
    (closeQuiet : texActualPhysicalEventTrace closeRows=[])
    (virtual : texActualVirtualRun source (2^s) (epochTotal s) input=some (output,reports))
    (serviceEvents : texActualExpectedEvents source (epochTotal s) reports=some (texActualPhysicalEventTrace serviceRows))
    (startCursor : start.cursor=epochTotal s) (startOrdinal : start.work.header.ordinal=epochTotal s)
    (openFence : ∀ t≤openPaid,∀ here before,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (here,before) → fence here.work.header.heads)
    (serviceFence : ∀ t≤servicePaid,∀ here before,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t opened=some (here,before) → fence here.work.header.heads)
    (closeFence : ∀ t≤closePaid,∀ here before,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t returned=some (here,before) → fence here.work.header.heads)
    (beginAt : texActualTreeBegin tree=0) (stopAt : texActualTreeStop tree=servicePaid)
    (cert : ClockTree.TexActualExponentCertificate source (epochTotal s) price s 0 tree)
    (coldBill : s=0 → openPaid=16 ∧ servicePaid=13 ∧ closePaid≤price)
    (positiveBill : 0<s → openPaid+closePaid≤price*2^s) :
    TexActualOuterMeasuredEpochBlockMaterial P source coins price s (openPaid+servicePaid+closePaid) start finish
      ((openRows++serviceRows)++closeRows) input output reports tree fence :=by
  let M:=originalPaperPreDriver P
  let F:=fun x : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g))=>fence x.work.header.heads
  have first:=texActualRunWorkJoinEveryPrefixMaterial M source coins openPaid servicePaid start opened returned openRows serviceRows F
    openWork serviceWork openFence serviceFence
  have all:=texActualRunWorkJoinEveryPrefixMaterial M source coins (openPaid+servicePaid) closePaid start returned finish
    (openRows++serviceRows) closeRows F first.1 closeWork first.2 closeFence
  have trace : texActualPhysicalEventTrace ((openRows++serviceRows)++closeRows)=texActualPhysicalEventTrace serviceRows:=by
    rw [texActualPhysicalEventTraceAppend,texActualPhysicalEventTraceAppend,openQuiet,closeQuiet,List.nil_append,List.append_nil]
  have events : texActualExpectedEvents source (epochTotal s) reports=some (texActualPhysicalEventTrace ((openRows++serviceRows)++closeRows)):=by
    rw [trace]
    exact serviceEvents
  have length:=(texActualVirtualRunLengthAndHeadEnvelope source (2^s) (epochTotal s) input output reports virtual).1
  have counts:=texActualExpectedEventCounts source (epochTotal s) reports _ events
  have clocks:=texActualOriginalRunEventClocks P source coins (openPaid+servicePaid+closePaid) start finish
    ((openRows++serviceRows)++closeRows) all.1
  have cur : finish.cursor=epochTotal (s+1):=by rw [clocks.1,counts.1,length,startCursor]; rfl
  have ord : finish.work.header.ordinal=epochTotal (s+1):=by rw [clocks.2,counts.2,length,startOrdinal]; rfl
  have charged : openPaid+servicePaid+closePaid≤texActualOuterEpochChargeMaterial price s tree:=by
    by_cases zero:s=0
    · obtain ⟨a,b,c⟩:=coldBill zero
      rw [texActualOuterEpochChargeMaterial,ite_eq_left zero,a,b]
      omega
    · have boundary:=positiveBill (Nat.pos_of_ne_zero zero)
      have elapsed : tree.elapsed=servicePaid:=by
        rw [texActualTreeElapsedAbsolute,beginAt,stopAt,Nat.sub_zero]
      rw [texActualOuterEpochChargeMaterial,ite_eq_right zero,elapsed]
      omega
  exact ⟨all.1,virtual,events,startCursor,startOrdinal,cur,ord,all.2,
    texActualRunWorkReportHeadFenceMaterial M source coins (openPaid+servicePaid+closePaid) start finish
      ((openRows++serviceRows)++closeRows) all.1 fence all.2,charged,cert⟩

end TwoTapes.Physical.Preparation
