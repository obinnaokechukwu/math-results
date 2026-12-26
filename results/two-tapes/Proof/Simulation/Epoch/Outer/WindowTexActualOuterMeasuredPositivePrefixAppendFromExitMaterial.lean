module
public import WindowTexActualOuterMeasuredPrefixMaterial
public import WindowTexActualVirtualExitRelationMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- One actual positive root virtual exit, actual quiet opening
and closing, and the service's own measured Work/tree extend the
already attained finite prefix. The report list is recovered from
that actual exit, not independently elected. Neither a future
run nor a recursive existence theorem occurs among the conclusions. -/
theorem texActualOuterMeasuredPositivePrefixAppendFromExitMaterial
    {Q Sym : Type} {q a b k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (price arena s oldPaid openPaid servicePaid closePaid : Nat) (positive : 0<s)
    (origin : Fin 2→Int)
    (start mid opened returned finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (oldRows openRows serviceRows closeRows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (initial current output : TexActualVirtualRecordMaterial k g) (oldReports : List (Fin k→Fin g)) (trees : List ClockTree) (tree : ClockTree)
    (old : TexActualOuterMeasuredPrefixMaterial P source coins price arena s oldPaid origin start mid oldRows initial current oldReports trees)
    (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (child returnedChild : Configuration q a b) (D0 : Int)
    (actualExit : TexActualVirtualExitMaterial source (2^s) (epochTotal s) D0 read marked child returnedChild current output serviceRows)
    (openWork : texUnitOriginalRunWork (originalPaperPreDriver P) source coins openPaid mid=some (opened,openRows))
    (serviceWork : texUnitOriginalRunWork (originalPaperPreDriver P) source coins servicePaid opened=some (returned,serviceRows))
    (closeWork : texUnitOriginalRunWork (originalPaperPreDriver P) source coins closePaid returned=some (finish,closeRows))
    (openQuiet : texActualPhysicalEventTrace openRows=[])
    (closeQuiet : texActualPhysicalEventTrace closeRows=[])
    (openFence : ∀ t≤openPaid,∀ here rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t mid=some (here,rs) →
      TexActualOuterEpochHeadFenceMaterial origin arena s here.work.header.heads)
    (serviceFence : ∀ t≤servicePaid,∀ here rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t opened=some (here,rs) →
      TexActualOuterEpochHeadFenceMaterial origin arena s here.work.header.heads)
    (closeFence : ∀ t≤closePaid,∀ here rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t returned=some (here,rs) →
      TexActualOuterEpochHeadFenceMaterial origin arena s here.work.header.heads)
    (beginAt : texActualTreeBegin tree=0) (stopAt : texActualTreeStop tree=servicePaid)
    (cert : ClockTree.TexActualExponentCertificate source (epochTotal s) price s 0 tree)
    (bill : openPaid+closePaid≤price*2^s) :
    ∃ reports,
      TexActualOuterMeasuredEpochBlockMaterial P source coins price s (openPaid+servicePaid+closePaid)
        mid finish ((openRows++serviceRows)++closeRows) current output reports tree
        (TexActualOuterEpochHeadFenceMaterial origin arena s) ∧
      TexActualOuterMeasuredPrefixMaterial P source coins price arena (s+1) (oldPaid+(openPaid+servicePaid+closePaid))
        origin start finish (oldRows++((openRows++serviceRows)++closeRows)) initial output (oldReports++reports) (trees++[tree]) :=by
  obtain ⟨reports,virtual,events,_,_⟩:=actualExit
  have block:=texActualOuterMeasuredEpochBlockOfThreePhasesMaterial P source coins price s openPaid servicePaid closePaid
    mid opened returned finish openRows serviceRows closeRows current output reports tree
    (TexActualOuterEpochHeadFenceMaterial origin arena s) openWork serviceWork closeWork openQuiet closeQuiet
    virtual events old.finishCursor old.finishOrdinal openFence serviceFence closeFence beginAt stopAt cert
    (fun zero=>False.elim (Nat.ne_of_gt positive zero)) (fun _=>bill)
  have extended:=texActualOuterMeasuredPrefixAppendMaterial P source coins price arena s oldPaid (openPaid+servicePaid+closePaid)
    origin start mid finish oldRows ((openRows++serviceRows)++closeRows) initial current output oldReports reports trees tree old block
  exact ⟨reports,block,extended⟩

end TwoTapes.Physical.Preparation
