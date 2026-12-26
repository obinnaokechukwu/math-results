module
public import WindowTexActualMeasuredFrameOrderedSlotFoldMaterial
public import WindowTexActualCausalMeasuredFrameForkMaterial
public import WindowTexActualRelativeChildTreeEvidenceMaterial
public import WindowTexActualRunWorkProperReturnAvoidanceMaterial
public import WindowTexActualStrictChildSourceIntervalMaterial
public import WindowTexActualRecursiveI4EndpointReceiptMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The original positive measured frame endpoint assembly, now
using the actual causal datum sequence and the same strict child tree
exposed by each real child receipt. The actual per-edge Work, firstness,
stationary endpoint custody and final raw recordLeft remain required.
The parent is not independently elected or assumed reached. -/
theorem texActualPositiveFrameEndpointReceiptOfCausalMeasuredDataMaterial
    {q u v a b k g : Nat} {OA OB : Type}
    (S : Table q a b) (zero returned : Fin q) (launch : Fin u) (high : Fin a→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (token first last : Fin b→Bool)
    (permanentA : Option (TexTwoTapeOriginalWord a b)→OA)
    (stationaryB : Option (TexTwoTapeOriginalWord a b)→OB) (recordLeft : Fin b→Bool)
    (epochStart price row s K SB openingPaid : Nat) (A1 Bp : Int) (failed : Bool)
    (c finish : Configuration q a b)
    (ctrl virt : Fin v) (ordinal coin cursor ord co cur : Nat)
    (latch lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB : Int→Prop)
    (openingRows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (phys : Nat→TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (logical : Nat→TexActualVirtualRecordMaterial k g)
    (data : Nat→TexActualCausalFrameSlotDatumMaterial
      (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g))
    (childFinish : Fin (arity s)→Configuration q a b)
    (childRows : Fin (arity s)→List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))) :
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let start:=texActualNonrootPhysicalWrap (u:=u) c ctrl ordinal coin cursor latch
    let lastState:=texActualNonrootPhysicalWrap (u:=u) finish virt ord co cur lat
    let L:=2^s
    let slots:=arity s
    let m:=2^(s-decrement s)
    let D0:=Bp+Int.ofNat s
    let prePaid:=fun j=>(data j).prePaid
    let childPaid:=fun j=>(data j).childPaid
    let postPaid:=fun j=>(data j).postPaid
    let parentAt:=clockSum (fun j=>(data j).prePaid+2+(data j).postPaid)
    let childAt:=clockSum (fun j=>(data j).childPaid)
    let edgeRows:=fun j=>(data j).rows
    let edgeReports:=fun j=>(data j).reports
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord a b)=>match w with
      | some (.inr y)=>some (token y,first y,last y)
      | _=>none
    let fence:=fun z : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))=>
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
        A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*L)∧
        Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (SB*L))∧
      (∀i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (start.work.tape (1,Bp+Int.ofNat i)))∧
      (∀j,permanentA (z.work.tape (0,j))=permanentA (start.work.tape (0,j)))
    0<s →
    phys slots=lastState →
    (finish.state=returned∧finish.headA=A1∧finish.headB=Bp) →
    0<openingPaid+(parentAt slots+childAt slots) →
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins openingPaid start=some (phys 0,openingRows) →
    texActualPhysicalEventTrace openingRows=[] →
    (∀t≤openingPaid,∀z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→fence z) →
    (∀t<openingPaid,∀z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
      ¬TexActualWrappedFrameAtReturned returned A1 Bp z) →
    (∀ j,j<slots→texUnitOriginalRunWork (originalPaperPreDriver P) source coins
      (prePaid j+2+postPaid j+childPaid j) (phys j)=some (phys (j+1),edgeRows j)) →
    (∀ j,j<slots→texActualVirtualRun source m (phys j).cursor (logical j)=some (logical (j+1),edgeReports j)) →
    (∀ j,j<slots→texActualExpectedEvents source (phys j).cursor (edgeReports j)=some (texActualPhysicalEventTrace (edgeRows j))) →
    (∀ j,j<slots→∀ t≤prePaid j+2+postPaid j+childPaid j,∀ z rs,
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (phys j)=some (z,rs)→fence z) →
    (∀ j,j<slots→∀ t<prePaid j+2+postPaid j+childPaid j,∀ z rs,
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (phys j)=some (z,rs)→
        ¬TexActualWrappedFrameAtReturned returned A1 Bp z) →
    (∀ i≤4*L,stationaryB ((phys 0).work.tape (1,D0+Int.ofNat i))=stationaryB (start.work.tape (1,D0+Int.ofNat i))) →
    (∀ j,j<slots→∀ i≤4*L,stationaryB ((phys (j+1)).work.tape (1,D0+Int.ofNat i))=
      stationaryB ((phys j).work.tape (1,D0+Int.ofNat i))) →
    (∀ i≤4*L,(match (phys slots).work.tape (1,D0+Int.ofNat i) with
      | some (.inr w)=>some (recordLeft w)
      | _=>none)=some (decide (i=0))) →
    (∀ j : Fin slots,TexActualRelativeChildTreeEvidenceMaterial P source coins read marked epochStart price
      (s-decrement s) row slots j.val (childPaid j.val) (data j.val).tree (childFinish j) (childRows j)) →
    openingPaid+parentAt slots≤price*(L+if failed then slots*L else 0) →
    (failed=true→TexOriginalPhysicalNodeGap source epochStart s row) →
    TexActualVirtualStationaryColumns L read marked (fun i=>c.tapeB (D0+Int.ofNat i.val)) (logical 0) (logical 0) →
    TexActualVirtualStationaryColumns L read marked (fun i=>finish.tapeB (D0+Int.ofNat i.val)) (logical 0) (logical slots) →
    TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last
      permanentA stationaryB recordLeft epochStart price row s K SB A1 Bp c (logical 0)
      ctrl ordinal coin cursor latch ownsA ownsB := by
  intro P start lastState L slots m D0 prePaid childPaid postPaid parentAt childAt edgeRows edgeReports headerObserve fence
    positive finalAt finalReturn paidPos openingWork openingQuiet openingFence openingAvoid edgeWork edgeVirtual edgeEvents edgeFence edgeAvoid
    openingKeep edgeKeep closingLeft childEvidence parentBound failureGap inColumns outColumns
  have parentZero : parentAt 0=0 := rfl
  have childZero : childAt 0=0 := rfl
  have parentStep : ∀ j,j<slots→parentAt (j+1)=parentAt j+prePaid j+2+postPaid j := by
    intro j _live
    change clockSum (fun l=>(data l).prePaid+2+(data l).postPaid) (j+1)=
      clockSum (fun l=>(data l).prePaid+2+(data l).postPaid) j+(data j).prePaid+2+(data j).postPaid
    rw [clockSum]
    omega
  have childStep : ∀ j,j<slots→childAt (j+1)=childAt j+childPaid j := by
    intro j _live
    rfl
  have width : slots*m=L := by
    change arity s*2^(s-decrement s)=2^s
    exact (texActualStrictChildScaleAndDateMaterial s row 0 epochStart positive).2.2.1
  have originFence : fence (phys 0) := openingFence openingPaid (Nat.le_refl _) (phys 0) openingRows openingWork
  obtain ⟨bodyRows,bodyReports,bodyWork,bodyRun,bodyWord,bodyCur,bodyOrd,bodyFence⟩ :=
    texActualMeasuredFrameOrderedSlotFoldMaterial P source coins m slots phys logical prePaid childPaid postPaid parentAt childAt
      edgeRows edgeReports fence parentZero childZero parentStep childStep edgeWork edgeVirtual edgeEvents edgeFence originFence
      slots (Nat.le_refl _)
  obtain ⟨_avoidRows,_avoidWork,bodyAvoid⟩ :=
    texActualMeasuredOrderedSlotProperAvoidanceMaterial P source coins slots phys prePaid childPaid postPaid parentAt childAt
      edgeRows (TexActualWrappedFrameAtReturned returned A1 Bp) parentZero childZero parentStep childStep edgeWork edgeAvoid
      slots (Nat.le_refl _)
  obtain ⟨whole,allFence⟩ := texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P) source coins
    openingPaid (parentAt slots+childAt slots) start (phys 0) (phys slots) openingRows bodyRows fence
    openingWork bodyWork openingFence bodyFence
  have early := texActualRunWorkJoinProperAvoidanceMaterial (originalPaperPreDriver P) source coins
    openingPaid (parentAt slots+childAt slots) start (phys 0) (phys slots) openingRows bodyRows
    (TexActualWrappedFrameAtReturned returned A1 Bp) openingWork bodyWork openingAvoid bodyAvoid
  obtain ⟨openCur,openOrd⟩ := texActualOriginalRunEventClocks P source coins openingPaid start (phys 0) openingRows openingWork
  rw [openingQuiet] at openCur openOrd
  have cursor0 : (phys 0).cursor=cursor := by
    change (phys 0).cursor=cursor+0 at openCur
    omega
  have ordinal0 : (phys 0).work.header.ordinal=ordinal := by
    change (phys 0).work.header.ordinal=ordinal+0 at openOrd
    omega
  rw [width,cursor0] at bodyRun
  rw [cursor0] at bodyWord
  have fullWord : texActualExpectedEvents source cursor bodyReports=some (texActualPhysicalEventTrace (openingRows++bodyRows)) := by
    rw [texActualPhysicalEventTraceAppend,openingQuiet,List.nil_append]
    exact bodyWord
  rw [finalAt,cursor0,width] at bodyCur
  rw [finalAt,ordinal0,width] at bodyOrd
  rw [finalAt] at whole
  have virtual : TexActualVirtualExitMaterial source L cursor D0 read marked c finish (logical 0) (logical slots) (openingRows++bodyRows) :=
    ⟨bodyReports,bodyRun,fullWord,inColumns,outColumns⟩
  let paid:=openingPaid+(parentAt slots+childAt slots)
  have relative (j : Nat) (hj : j<arity s) : texActualTreeBegin (data j).tree=0 ∧
      texActualTreeStop (data j).tree=(data j).childPaid ∧
      ClockTree.TexActualExponentCertificate source epochStart price (s-decrement s)
        (row*arity s+j) (data j).tree :=
    texActualRelativeChildTreeEvidenceMaterialTree P source coins read marked epochStart price
      (s-decrement s) row slots j (childPaid j) (data j).tree (childFinish ⟨j,hj⟩) (childRows ⟨j,hj⟩)
      (childEvidence ⟨j,hj⟩)
  have bound : openingPaid+parentAt slots+0≤price*(L+if failed then slots*L else 0) := by
    simpa only [Nat.add_zero] using parentBound
  let kids:=fun j : Fin slots=>texActualTreeShift
    (0+openingPaid+parentAt j.val+childAt j.val+(data j.val).prePaid) (data j.val).tree
  let tree:=ClockTree.fork 0 paid L slots failed kids
  have fork:=texActualCausalMeasuredFrameForkMaterial source s row epochStart price 0 openingPaid 0 failed data positive relative bound failureGap
  have sameClock : 0+openingPaid+parentAt slots+childAt slots+0=paid := by
    dsimp only [paid]
    omega
  have cert : ClockTree.TexActualExponentCertificate source epochStart price s row tree := by
    have native := fork.2.2.2.2
    change ClockTree.TexActualExponentCertificate source epochStart price s row
      (.fork 0 (0+openingPaid+parentAt slots+childAt slots+0) L slots failed kids) at native
    rw [sameClock] at native
    exact native
  have stationaryEnd : ∀ n≤slots,∀ i≤4*L,
      stationaryB ((phys n).work.tape (1,D0+Int.ofNat i))=stationaryB (start.work.tape (1,D0+Int.ofNat i)) := by
    intro n
    induction n with
    | zero =>
      intro _ i hi
      exact openingKeep i hi
    | succ n ih =>
      intro hn i hi
      exact (edgeKeep n (by omega) i hi).trans (ih (by omega) i hi)
  refine ⟨paid,finish,virt,ord,co,cur,lat,openingRows++bodyRows,logical slots,tree,
    paidPos,finalReturn.1,finalReturn.2.1,finalReturn.2.2,whole,virtual,bodyCur,bodyOrd,?_,early,?_,?_,?_,?_,?_,?_,rfl,rfl,cert⟩
  · intro t ht z rs work
    exact (allFence t ht z rs work).1
  · intro t ht z rs work
    exact (allFence t ht z rs work).2.1
  · intro t ht z rs work
    exact (allFence t ht z rs work).2.2
  · intro i hi
    change stationaryB (lastState.work.tape (1,D0+Int.ofNat i))=
      stationaryB (start.work.tape (1,D0+Int.ofNat i))
    rw [←finalAt]
    exact stationaryEnd slots (Nat.le_refl _) i hi
  · intro _ i hi
    have h:=closingLeft i hi
    rw [finalAt] at h
    change (some (recordLeft (finish.tapeB (D0+Int.ofNat i))) : Option Bool)=some (decide (i=0)) at h
    exact Option.some.inj h
  · intro impossible
    omega
  · intro impossible
    omega

end TwoTapes.Physical.Preparation
