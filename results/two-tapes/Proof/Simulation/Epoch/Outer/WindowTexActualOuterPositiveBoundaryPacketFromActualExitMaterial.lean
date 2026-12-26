module
public import WindowTexActualOuterMeasuredPrefixMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualOuterClosedEpochChartsMaterial
public import WindowTexActualOuterMeasuredClosedBoundaryPacketMaterial
public import WindowTexActualOuterMeasuredPositivePrefixAppendFromExitMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- At the actual attained boundary after s chronological epochs,
the next opening contains the original virtual heads. This follows
from the one accumulated actual virtual trajectory, not a separate
arbitrary head-bound certificate for each epoch. -/
theorem texActualOuterMeasuredPrefixCentersMaterial {Q Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (price arena s paid : Nat) (origin : Fin 2→Int)
    (start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (initial current : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g)) (trees : List ClockTree)
    (measured : TexActualOuterMeasuredPrefixMaterial P source coins price arena s paid origin start finish rows initial current reports trees)
    (cold : ∀ j,initial.head j=0) :
    ∀ j,-Int.ofNat (2^s-1)≤current.head j ∧ current.head j≤Int.ofNat (2^s-1) :=by
  have bound:=(texActualVirtualRunLengthAndHeadEnvelope source (epochTotal s) 0 initial current reports measured.actualVirtual).2
  intro j
  have h:=bound j
  have total : epochTotal s=2^s-1:=by
    have eq:=epochTotal_eq s
    omega
  rw [cold j,total,Int.zero_sub,Int.zero_add] at h
  exact h

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual measured block ends at the very wrapped physical
configuration used by the next initializer. The old logical head
envelope comes from the one accumulated real virtual prefix.
Append the block and derive the next actual closed chart from the
same block's virtual output and the physical close fields. -/
theorem texActualOuterMeasuredPrefixAppendClosedChartMaterial
    {q u v a b k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (price arena s oldPaid newPaid : Nat) (origin : Fin 2→Int)
    (start mid : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (result : Configuration q a b) (virt : Fin v) (ord co cur : Nat)
    (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (oldRows newRows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (initial current output : TexActualVirtualRecordMaterial k g)
    (oldReports newReports : List (Fin k→Fin g)) (trees : List ClockTree) (tree : ClockTree)
    (old : TexActualOuterMeasuredPrefixMaterial P source coins price arena s oldPaid origin start mid oldRows initial current oldReports trees)
    (cold : ∀ j,initial.head j=0)
    (readA : Fin a→Fin k→Fin g×Bool)
    (low high token first last : Fin b→Bool)
    (growEntry : Fin q) (D0 : Int)
    (mode : result.state=growEntry) (aHome : result.headA=0) (bHome : result.headB=D0)
    (permanent : ∀ z j,readA (result.tapeA z) j=(output.data j z,decide (z=output.head j)))
    (master : ∀ i<2^s,let w:=result.tapeB (D0+Int.ofNat i);low w=decide (i=0)∧high w=decide (i+1=2^s))
    (header : ∀ i,0<i → i≤s → let w:=result.tapeB (D0-Int.ofNat i);token w=true∧first w=decide (i=s)∧last w=decide (i=1))
    (empty : s=0 → token (result.tapeB (D0-1))=false) :
    let finish:=texActualNonrootPhysicalWrap (u:=u) result virt ord co cur lat
    TexActualOuterMeasuredEpochBlockMaterial P source coins price s newPaid mid finish newRows current output newReports tree
      (TexActualOuterEpochHeadFenceMaterial origin arena s) →
    TexActualOuterMeasuredPrefixMaterial P source coins price arena (s+1) (oldPaid+newPaid) origin start finish
      (oldRows++newRows) initial output (oldReports++newReports) (trees++[tree]) ∧
    TexActualOuterClosedEpochChartsMaterial readA low high token first last growEntry D0 s result output :=by
  intro finish block
  have envelope:=texActualOuterMeasuredPrefixCentersMaterial P source coins price arena s oldPaid origin start mid oldRows initial current oldReports trees old cold
  have closed:=texActualOuterClosedEpochChartsFromMeasuredCloseMaterial readA low high token first last growEntry D0 s result
    source current output newReports block.actualVirtual (fun j=>(envelope j).1) (fun j=>(envelope j).2)
    mode aHome bHome permanent master header empty
  exact ⟨texActualOuterMeasuredPrefixAppendMaterial P source coins price arena s oldPaid newPaid origin start mid finish
    oldRows newRows initial current output oldReports newReports trees tree old block,closed⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Extend the one compact attained boundary by an already
measured actual block, on the same P and its actual finish.
This only packages the native measured append and physical
closed chart theorem; no future execution hypothesis is hidden
in the boundary packet. -/
theorem texActualOuterMeasuredClosedBoundaryPacketAppendMaterial
    {q u v a b k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (price arena s : Nat) (origin : Fin 2→Int)
    (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (initial : TexActualVirtualRecordMaterial k g) (cold : ∀ j,initial.head j=0)
    (readA : Fin a→Fin k→Fin g×Bool) (low high token first last : Fin b→Bool)
    (growEntry : Fin q) (D0 : Int)
    (old : TexActualOuterMeasuredClosedBoundaryPacketMaterial P source coins price arena s origin start initial readA low high token first last growEntry D0)
    (result : Configuration q a b) (virt : Fin v) (ord co cur newPaid : Nat)
    (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (newRows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (output : TexActualVirtualRecordMaterial k g) (newReports : List (Fin k→Fin g)) (tree : ClockTree)
    (mode : result.state=growEntry) (aHome : result.headA=0) (bHome : result.headB=D0)
    (permanent : ∀ z j,readA (result.tapeA z) j=(output.data j z,decide (z=output.head j)))
    (master : ∀ i<2^(s+1),let w:=result.tapeB (D0+Int.ofNat i);low w=decide (i=0)∧high w=decide (i+1=2^(s+1)))
    (header : ∀ i,0<i → i≤s+1 → let w:=result.tapeB (D0-Int.ofNat i);token w=true∧first w=decide (i=s+1)∧last w=decide (i=1))
    (actual : TexActualOuterMeasuredEpochBlockMaterial P source coins price (s+1) newPaid
      (texActualNonrootPhysicalWrap (u:=u) old.finish old.virt old.ordinal old.coin old.cursor old.latch)
      (texActualNonrootPhysicalWrap (u:=u) result virt ord co cur lat) newRows old.logical output newReports tree
      (TexActualOuterEpochHeadFenceMaterial origin arena (s+1))) :
    ∃ next : TexActualOuterMeasuredClosedBoundaryPacketMaterial P source coins price arena (s+1) origin start initial readA low high token first last growEntry D0,
      next.finish=result ∧ next.virt=virt ∧ next.ordinal=ord ∧ next.coin=co ∧ next.cursor=cur ∧ next.latch=lat ∧
      next.paid=old.paid+newPaid ∧ next.rows=old.rows++newRows ∧ next.logical=output ∧
      next.reports=old.reports++newReports ∧ next.trees=old.trees++[tree] :=by
  have both:=texActualOuterMeasuredPrefixAppendClosedChartMaterial P source coins price arena (s+1) old.paid newPaid origin start
    (texActualNonrootPhysicalWrap (u:=u) old.finish old.virt old.ordinal old.coin old.cursor old.latch)
    result virt ord co cur lat old.rows newRows initial old.logical output old.reports newReports old.trees tree old.measured cold
    readA low high token first last growEntry D0 mode aHome bHome permanent master header (by intro no; omega) actual
  let next : TexActualOuterMeasuredClosedBoundaryPacketMaterial P source coins price arena (s+1) origin start initial readA low high token first last growEntry D0:={
    finish:=result
    virt:=virt
    ordinal:=ord
    coin:=co
    cursor:=cur
    latch:=lat
    paid:=old.paid+newPaid
    rows:=old.rows++newRows
    logical:=output
    reports:=old.reports++newReports
    trees:=old.trees++[tree]
    measured:=both.1
    closed:=both.2
  }
  exact ⟨next,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- On one attained compact outer boundary, concatenate the real
quiet opener, one actual positive virtual exit/service Work, and
real quiet close. The measured service's own rows and clock tree
determine the report list. Package the actual resulting closed
boundary via the existing same-run append and physical chart.
This is not a proof that an arbitrary positive root service exists:
the actual reached recursive receipt must provide its true Work. -/
theorem texActualOuterPositiveBoundaryPacketFromActualExitMaterial
    {q u v a b k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (price arena s : Nat) (origin : Fin 2→Int)
    (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (initial : TexActualVirtualRecordMaterial k g) (cold : ∀ j,initial.head j=0)
    (readA : Fin a→Fin k→Fin g×Bool) (low high token first last : Fin b→Bool)
    (growEntry : Fin q) (D0 : Int)
    (old : TexActualOuterMeasuredClosedBoundaryPacketMaterial P source coins price arena s origin start initial readA low high token first last growEntry D0)
    (openPaid servicePaid closePaid : Nat)
    (openVirt : Fin v) (openOrd openCo openCur : Nat)
    (openLat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (result : Configuration q a b) (virt : Fin v) (ord co cur : Nat)
    (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (openRows serviceRows closeRows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (output : TexActualVirtualRecordMaterial k g) (tree : ClockTree)
    (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (child returnedChild : Configuration q a b)
    (actualExit : TexActualVirtualExitMaterial source (2^(s+1)) (epochTotal (s+1)) D0 read marked child returnedChild old.logical output serviceRows)
    (mode : result.state=growEntry) (aHome : result.headA=0) (bHome : result.headB=D0)
    (permanent : ∀ z j,readA (result.tapeA z) j=(output.data j z,decide (z=output.head j)))
    (master : ∀ i<2^(s+1),let w:=result.tapeB (D0+Int.ofNat i);low w=decide (i=0)∧high w=decide (i+1=2^(s+1)))
    (header : ∀ i,0<i → i≤s+1 → let w:=result.tapeB (D0-Int.ofNat i);token w=true∧first w=decide (i=s+1)∧last w=decide (i=1)) :
    let mid:=texActualNonrootPhysicalWrap (u:=u) old.finish old.virt old.ordinal old.coin old.cursor old.latch
    let opened:=texActualNonrootPhysicalWrap (u:=u) child openVirt openOrd openCo openCur openLat
    let returned:=texActualNonrootPhysicalWrap (u:=u) returnedChild virt ord co cur lat
    let finish:=texActualNonrootPhysicalWrap (u:=u) result virt ord co cur lat
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins openPaid mid=some (opened,openRows) →
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins servicePaid opened=some (returned,serviceRows) →
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins closePaid returned=some (finish,closeRows) →
    texActualPhysicalEventTrace openRows=[] →
    texActualPhysicalEventTrace closeRows=[] →
    (∀ t≤openPaid,∀ here rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t mid=some (here,rs) →
      TexActualOuterEpochHeadFenceMaterial origin arena (s+1) here.work.header.heads) →
    (∀ t≤servicePaid,∀ here rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t opened=some (here,rs) →
      TexActualOuterEpochHeadFenceMaterial origin arena (s+1) here.work.header.heads) →
    (∀ t≤closePaid,∀ here rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t returned=some (here,rs) →
      TexActualOuterEpochHeadFenceMaterial origin arena (s+1) here.work.header.heads) →
    texActualTreeBegin tree=0 → texActualTreeStop tree=servicePaid →
    ClockTree.TexActualExponentCertificate source (epochTotal (s+1)) price (s+1) 0 tree →
    openPaid+closePaid≤price*2^(s+1) →
    ∃ next : TexActualOuterMeasuredClosedBoundaryPacketMaterial P source coins price arena (s+1) origin start initial readA low high token first last growEntry D0,
      next.finish=result ∧ next.virt=virt ∧ next.ordinal=ord ∧ next.coin=co ∧ next.cursor=cur ∧ next.latch=lat ∧
      next.paid=old.paid+(openPaid+servicePaid+closePaid) ∧ next.rows=old.rows++((openRows++serviceRows)++closeRows) ∧
      next.logical=output ∧ next.trees=old.trees++[tree] :=by
  intro mid opened returned finish openWork serviceWork closeWork openQuiet closeQuiet openFence serviceFence closeFence beginAt stopAt cert bill
  have built:=texActualOuterMeasuredPositivePrefixAppendFromExitMaterial P source coins price arena (s+1) old.paid openPaid servicePaid closePaid
    (by omega) origin start mid opened returned finish old.rows openRows serviceRows closeRows initial old.logical output old.reports old.trees tree old.measured
    read marked child returnedChild D0 actualExit openWork serviceWork closeWork openQuiet closeQuiet openFence serviceFence closeFence beginAt stopAt cert bill
  let reports:=Classical.choose built
  have block:=(Classical.choose_spec built).1
  have packed:=texActualOuterMeasuredClosedBoundaryPacketAppendMaterial P source coins price arena s origin start initial cold readA low high token first last growEntry D0
    old result virt ord co cur (openPaid+servicePaid+closePaid) lat ((openRows++serviceRows)++closeRows) output reports tree
    mode aHome bHome permanent master header block
  obtain ⟨next,eq,ve,oe,ce,cue,le,pe,re,loge,_reports,treese⟩:=packed
  exact ⟨next,eq,ve,oe,ce,cue,le,pe,re,loge,treese⟩

end TwoTapes.Physical.Preparation
