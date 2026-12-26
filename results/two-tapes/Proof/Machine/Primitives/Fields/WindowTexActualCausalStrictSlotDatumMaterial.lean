module
public import WindowTexActualCausalMeasuredFrameSlotFoldMaterial
public import WindowTexActualFixedProgramMeasuredFrameSlotMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The selected strict child datum ties its relative tree to the actual
measured caller edge: actual pre-work reaches one child, actual child
work reaches its real return, the actual two caller ticks are included
in strictRows, then actual post-work reaches the next invariant.
The separate child report list is the one used in the relative tree
receipt, not a replacement chosen after the parent fold. -/
def TexActualCausalStrictSlotChildEvidenceMaterial
    {q u v a b k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (epochStart price exponent parentRow slots j : Nat)
    (x y : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))×TexActualVirtualRecordMaterial k g)
    (d : TexActualCausalFrameSlotDatumMaterial
      (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g)) : Prop :=
  let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
    (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))
  let Report:=TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)
  ∃ (child childFinish afterChild : Configuration q a b)
    (ctrl virt : Fin v) (ord co cur ord' co' cur' : Nat)
    (lat lat' : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (preRows childRows callerRows postRows : List Report),
    let childStart:=texActualNonrootPhysicalWrap (u:=u) child ctrl ord co cur lat
    let returned:=texActualNonrootPhysicalWrap (u:=u) childFinish virt ord' co' cur' lat'
    let resumed:=texActualNonrootPhysicalWrap (u:=u) afterChild virt ord' co' cur' lat'
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    Work d.prePaid x.1=some (childStart,preRows) ∧
    Work d.childPaid childStart=some (returned,childRows) ∧
    Work 2 returned=some (resumed,callerRows) ∧
    Work d.postPaid (resumed : State)=some (y.1,postRows) ∧
    d.rows=(preRows++(childRows++callerRows))++postRows ∧
    cur=epochStart+(parentRow*slots+j)*2^exponent ∧
    TexActualVirtualExitMaterial source (2^exponent) cur (child.headB+Int.ofNat exponent)
      read marked child childFinish x.2 y.2 childRows ∧
    cur'=cur+2^exponent ∧ ord'=ord+2^exponent ∧
    texActualTreeBegin d.tree=0 ∧ texActualTreeStop d.tree=d.childPaid ∧
    ClockTree.TexActualExponentCertificate source epochStart price exponent (parentRow*slots+j) d.tree

/-- Real adjacent pre/strict-child/caller/post Work gives one causal
slot datum and its actual child evidence.  This reuses the verified
same-program measured slot join; the selected tree is the actual
strict call's own tree. No future total parent run or later slot. -/
theorem texActualCausalStrictSlotDatumMaterial
    {q u v a b k g : Nat}
    (S : Table q a b) (zero returned : Fin q) (launch : Fin u) (high : Fin a→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (epochStart price exponent parentRow slots j prePaid childPaid postPaid : Nat)
    (child childFinish afterChild : Configuration q a b)
    (ctrl virt : Fin v) (ord co cur ord' co' cur' : Nat)
    (lat lat' : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (x y : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (logical out : TexActualVirtualRecordMaterial k g) (tree : ClockTree)
    (preRows childRows callerRows postRows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (fence : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))→Prop) :
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let start:=texActualNonrootPhysicalWrap (u:=u) child ctrl ord co cur lat
    let stop:=texActualNonrootPhysicalWrap (u:=u) childFinish virt ord' co' cur' lat'
    let resumed:=texActualNonrootPhysicalWrap (u:=u) afterChild virt ord' co' cur' lat'
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let m:=(2:Nat)^exponent
    Work prePaid x=some (start,preRows) →
    Work childPaid start=some (stop,childRows) →
    Work 2 stop=some (resumed,callerRows) →
    Work postPaid resumed=some (y,postRows) →
    texActualPhysicalEventTrace preRows=[] → texActualPhysicalEventTrace postRows=[] →
    (∀ t≤prePaid,∀ z rs,Work t x=some (z,rs)→fence z) →
    (∀ t≤childPaid+2,∀ z rs,Work t start=some (z,rs)→fence z) →
    (∀ t≤postPaid,∀ z rs,Work t resumed=some (z,rs)→fence z) →
    TexActualVirtualExitMaterial source m cur (child.headB+Int.ofNat exponent) read marked child childFinish logical out childRows →
    TexActualVirtualExitMaterial source m cur (child.headB+Int.ofNat exponent) read marked child afterChild logical out (childRows++callerRows) →
    cur=epochStart+(parentRow*slots+j)*m → cur'=cur+m → ord'=ord+m →
    texActualTreeBegin tree=0 → texActualTreeStop tree=childPaid →
    ClockTree.TexActualExponentCertificate source epochStart price exponent (parentRow*slots+j) tree →
    ∃ d : TexActualCausalFrameSlotDatumMaterial
      (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g),
      d.prePaid=prePaid ∧ d.childPaid=childPaid ∧ d.postPaid=postPaid ∧ d.tree=tree ∧
      Work (d.prePaid+2+d.postPaid+d.childPaid) x=some (y,d.rows) ∧
      texActualVirtualRun source m x.cursor logical=some (out,d.reports) ∧
      texActualExpectedEvents source x.cursor d.reports=some (texActualPhysicalEventTrace d.rows) ∧
      (∀ t≤d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t x=some (z,rs)→fence z) ∧
      TexActualCausalStrictSlotChildEvidenceMaterial P source coins read marked epochStart price exponent parentRow slots j
        (x,logical) (y,out) d ∧
      texActualTreeBegin d.tree=0 ∧ texActualTreeStop d.tree=d.childPaid ∧
      ClockTree.TexActualExponentCertificate source epochStart price exponent (parentRow*slots+j) d.tree := by
  intro P start stop resumed Work m pre childWork caller post preQuiet postQuiet preFence strictFence postFence
    childExit strictExit sourceCursor childCursor childOrdinal beginAt stopAt cert
  have strictWork : Work (childPaid+2) start=some (resumed,childRows++callerRows) :=
    texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins childPaid 2 start stop resumed childRows callerRows childWork caller
  obtain ⟨reports,whole,virtual,events,_cursor,_ordinal,allFence⟩:=
    texActualFixedProgramMeasuredFrameSlotMaterial S zero returned launch high unit source coins prePaid childPaid postPaid m
      child afterChild ctrl virt ord co cur ord' co' cur' lat lat' x y preRows (childRows++callerRows) postRows
      fence logical out (child.headB+Int.ofNat exponent) read marked
      pre strictWork post preQuiet postQuiet preFence strictFence postFence strictExit
  let d : TexActualCausalFrameSlotDatumMaterial
      (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g):=
      ⟨prePaid,childPaid,postPaid,(preRows++(childRows++callerRows))++postRows,reports,tree⟩
  have evidence : TexActualCausalStrictSlotChildEvidenceMaterial P source coins read marked epochStart price exponent parentRow slots j
      (x,logical) (y,out) d := by
    exact ⟨child,childFinish,afterChild,ctrl,virt,ord,co,cur,ord',co',cur',lat,lat',preRows,childRows,callerRows,postRows,
      pre,childWork,caller,post,rfl,sourceCursor,childExit,childCursor,childOrdinal,beginAt,stopAt,cert⟩
  exact ⟨d,rfl,rfl,rfl,rfl,whole,virtual,events,allFence,evidence,beginAt,stopAt,cert⟩

end TwoTapes.Physical.Preparation
