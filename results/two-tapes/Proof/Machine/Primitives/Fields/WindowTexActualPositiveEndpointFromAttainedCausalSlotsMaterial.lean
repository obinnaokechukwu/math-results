module
public import WindowTexActualPositiveCausalMeasuredFrameEndpointReceiptMaterial
public import WindowTexActualCausalStrictSlotDatumMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual frame endpoint is assembled from the same attained causal slot datum and its strict Work slice. No independent child finish/report array is supplied: each is extracted from that very actual edge with the same tree. -/
theorem texActualPositiveEndpointFromAttainedCausalSlotsMaterial
    {q u v a b k g : Nat} {OA OB : Type}
    (S : Table q a b) (zero returned : Fin q) (launch : Fin u) (high : Fin a → Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (read : Fin b → Fin k → Fin g) (marked : Fin b → Fin k → Bool)
    (token first last : Fin b → Bool)
    (permanentA : Option (TexTwoTapeOriginalWord a b) → OA)
    (stationaryB : Option (TexTwoTapeOriginalWord a b) → OB) (recordLeft : Fin b → Bool)
    (epochStart price row s K SB openingPaid : Nat) (A1 Bp : Int) (failed : Bool)
    (c finish : Configuration q a b)
    (ctrl virt : Fin v) (ordinal coin cursor ord co cur : Nat)
    (latch lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB : Int → Prop)
    (openingRows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k → Fin g)))
    (phys : Nat → TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (logical : Nat → TexActualVirtualRecordMaterial k g)
    (data : Nat → TexActualCausalFrameSlotDatumMaterial
      (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k → Fin g)) (Fin k → Fin g))
 :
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
    (∀t≤openingPaid,∀z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) → fence z) →
    (∀t<openingPaid,∀z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
      ¬TexActualWrappedFrameAtReturned returned A1 Bp z) →
    (∀ j,j<slots → texUnitOriginalRunWork (originalPaperPreDriver P) source coins
      (prePaid j+2+postPaid j+childPaid j) (phys j)=some (phys (j+1),edgeRows j)) →
    (∀ j,j<slots → texActualVirtualRun source m (phys j).cursor (logical j)=some (logical (j+1),edgeReports j)) →
    (∀ j,j<slots → texActualExpectedEvents source (phys j).cursor (edgeReports j)=some (texActualPhysicalEventTrace (edgeRows j))) →
    (∀ j,j<slots → ∀ t≤prePaid j+2+postPaid j+childPaid j,∀ z rs,
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (phys j)=some (z,rs) → fence z) →
    (∀ j,j<slots → ∀ t<prePaid j+2+postPaid j+childPaid j,∀ z rs,
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (phys j)=some (z,rs) →
        ¬TexActualWrappedFrameAtReturned returned A1 Bp z) →
    (∀ i≤4*L,stationaryB ((phys 0).work.tape (1,D0+Int.ofNat i))=stationaryB (start.work.tape (1,D0+Int.ofNat i))) →
    (∀ j,j<slots → ∀ i≤4*L,stationaryB ((phys (j+1)).work.tape (1,D0+Int.ofNat i))=
      stationaryB ((phys j).work.tape (1,D0+Int.ofNat i))) →
    (∀ i≤4*L,(match (phys slots).work.tape (1,D0+Int.ofNat i) with
      | some (.inr w)=>some (recordLeft w)
      | _=>none)=some (decide (i=0))) →
    (∀ j<slots,TexActualCausalStrictSlotChildEvidenceMaterial P source coins read marked epochStart price
      (s-decrement s) row slots j (phys j,logical j) (phys (j+1),logical (j+1)) (data j)) →
    openingPaid+parentAt slots≤price*(L+if failed then slots*L else 0) →
    (failed=true → TexOriginalPhysicalNodeGap source epochStart s row) →
    TexActualVirtualStationaryColumns L read marked (fun i=>c.tapeB (D0+Int.ofNat i.val)) (logical 0) (logical 0) →
    TexActualVirtualStationaryColumns L read marked (fun i=>finish.tapeB (D0+Int.ofNat i.val)) (logical 0) (logical slots) →
    TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last
      permanentA stationaryB recordLeft epochStart price row s K SB A1 Bp c (logical 0)
      ctrl ordinal coin cursor latch ownsA ownsB := by
  intro P start lastState L slots m D0 prePaid childPaid postPaid parentAt childAt edgeRows edgeReports headerObserve fence
    positive finalAt finalReturn paidPos openingWork openingQuiet openingFence openingAvoid edgeWork edgeVirtual edgeEvents edgeFence edgeAvoid
    openingKeep edgeKeep closingLeft causal parentBound failureGap inColumns outColumns
  have childWitness (j:Fin slots):∃ (finishChild:Configuration q a b)
      (rowsChild:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k → Fin g))),
      TexActualRelativeChildTreeEvidenceMaterial P source coins read marked epochStart price
        (s-decrement s) row slots j.val (childPaid j.val) (data j.val).tree finishChild rowsChild :=by
    obtain ⟨child,childFinish,_afterChild,ctrlChild,virtChild,ordChild,coChild,curChild,ordEnd,coEnd,curEnd,latChild,latEnd,
      _preRows,childRows,_callerRows,_postRows,_pre,childWork,_caller,_post,_rows,sourceAt,childExit,curEq,ordEq,beginAt,stopAt,cert⟩:=
      causal j.val j.isLt
    exact ⟨childFinish,childRows,child,ctrlChild,virtChild,ordChild,coChild,curChild,ordEnd,coEnd,curEnd,latChild,latEnd,
      logical j.val,logical (j.val+1),sourceAt,childWork,childExit,curEq,ordEq,beginAt,stopAt,cert⟩
  let childFinish:Fin slots → Configuration q a b:=fun j=>Classical.choose (childWitness j)
  let childRows:Fin slots → List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k → Fin g)):=
    fun j=>Classical.choose (Classical.choose_spec (childWitness j))
  have childEvidence (j:Fin slots):TexActualRelativeChildTreeEvidenceMaterial P source coins read marked epochStart price
      (s-decrement s) row slots j.val (childPaid j.val) (data j.val).tree (childFinish j) (childRows j):=
    Classical.choose_spec (Classical.choose_spec (childWitness j))
  exact texActualPositiveFrameEndpointReceiptOfCausalMeasuredDataMaterial S zero returned launch high unit source coins read marked token first last
    permanentA stationaryB recordLeft epochStart price row s K SB openingPaid A1 Bp failed c finish ctrl virt ordinal coin cursor ord co cur latch lat ownsA ownsB
    openingRows phys logical data childFinish childRows positive finalAt finalReturn paidPos openingWork openingQuiet openingFence openingAvoid
    edgeWork edgeVirtual edgeEvents edgeFence edgeAvoid openingKeep edgeKeep closingLeft childEvidence parentBound failureGap inColumns outColumns
end TwoTapes.Physical.Preparation
