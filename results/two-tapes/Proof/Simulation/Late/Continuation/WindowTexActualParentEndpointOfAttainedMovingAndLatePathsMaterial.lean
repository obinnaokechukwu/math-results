module
public import WindowTexActualAttainedCausalPathSpliceMaterial
public import WindowTexActualPositiveEndpointFromAttainedCausalSlotsMaterial
public import WindowTexActualMeasuredCausalParentTariffSumMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Assembly at the attained moving-to-direct seam of one positive frame.
The prefix is the attained first/moving part; the suffix is the attained
fixed-exponent late part (possibly empty). Only the actual shared packet
is identified. Every Work edge, virtual report, strict-tree datum, original
parent rectangle and raw custody proof is transported with its own index.
The suffix tariff is charged only when the measured failure flag is true;
the physical gap is a separate observed-failure obligation. -/
theorem texActualParentEndpointOfAttainedMovingAndLatePathsMaterial
    {q u v a b k g : Nat} {OA OB : Type}
    (S : Table q a b) (zero returned : Fin q) (launch : Fin u) (high : Fin a→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (token first last : Fin b→Bool)
    (permanentA : Option (TexTwoTapeOriginalWord a b)→OA)
    (stationaryB : Option (TexTwoTapeOriginalWord a b)→OB) (recordLeft : Fin b→Bool)
    (epochStart price row s K SB openingPaid blocks startupConstant cut : Nat) (A1 Bp : Int) (failed : Bool)
    (c finish : Configuration q a b)
    (ctrl virt : Fin v) (ordinal coin cursor ord co cur : Nat)
    (latch lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB : Int→Prop)
    (openingRows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))) :
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let start:=texActualNonrootPhysicalWrap (u:=u) c ctrl ordinal coin cursor latch
    let lastState:=texActualNonrootPhysicalWrap (u:=u) finish virt ord co cur lat
    let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))
    let X:=State×TexActualVirtualRecordMaterial k g
    let D:=TexActualCausalFrameSlotDatumMaterial
      (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g)
    let L:=2^s
    let slots:=arity s
    let m:=2^(s-decrement s)
    let D0:=Bp+Int.ofNat s
    let remaining:=slots-cut
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord a b)=>match w with
      | some (.inr y)=>some (token y,first y,last y)
      | _=>none
    let fence:=fun z:State=>
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
        A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*L)∧
        Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (SB*L))∧
      (∀ i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (start.work.tape (1,Bp+Int.ofNat i)))∧
      (∀ j,permanentA (z.work.tape (0,j))=permanentA (start.work.tape (0,j)))
    let edge:=fun (j:Nat) (x y:X) (d:D)=>
      Work (d.prePaid+2+d.postPaid+d.childPaid) x.1=some (y.1,d.rows) ∧
      texActualVirtualRun source m x.1.cursor x.2=some (y.2,d.reports) ∧
      texActualExpectedEvents source x.1.cursor d.reports=some (texActualPhysicalEventTrace d.rows) ∧
      (∀ t≤d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t x.1=some (z,rs)→fence z) ∧
      TexActualCausalStrictSlotChildEvidenceMaterial P source coins read marked epochStart price (s-decrement s) row slots j x y d ∧
      (∀ t<d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t x.1=some (z,rs)→
        ¬TexActualWrappedFrameAtReturned returned A1 Bp z) ∧
      (∀ i≤4*L,stationaryB (y.1.work.tape (1,D0+Int.ofNat i))=stationaryB (x.1.work.tape (1,D0+Int.ofNat i)))
    let firstBill:=7*K+8*blocks+166+48*k+k*(7*K+190+2*(blocks+2)+2*k)
    let movingBill:=8*blocks+3*K+122+k*(221+2*blocks+4*k)
    let endingBill:=5*blocks+4*K+86+k*(102+3*K+2*k)
    let lateBill:=5*K+150+6*(blocks+2)+56*k
    let bill:=fun (d:D)=>d.prePaid+2+d.postPaid
    ∀ (before after:Nat→X) (firstData lastData:Nat→D),
    0<s → 0<cut → cut≤slots →
    price=texOriginalActualFixedGlobalPrice k K blocks startupConstant →
    (cut<slots → failed=true) →
    after 0=before cut →
    (after remaining).1=lastState →
    (finish.state=returned∧finish.headA=A1∧finish.headB=Bp) →
    Work openingPaid start=some ((before 0).1,openingRows) →
    texActualPhysicalEventTrace openingRows=[] →
    (∀ t≤openingPaid,∀ z rs,Work t start=some (z,rs)→fence z) →
    (∀ t<openingPaid,∀ z rs,Work t start=some (z,rs)→¬TexActualWrappedFrameAtReturned returned A1 Bp z) →
    (∀ j<cut,edge j (before j) (before (j+1)) (firstData j)) →
    (∀ j<remaining,edge (cut+j) (after j) (after (j+1)) (lastData j)) →
    (∀ i≤4*L,stationaryB ((before 0).1.work.tape (1,D0+Int.ofNat i))=
      stationaryB (start.work.tape (1,D0+Int.ofNat i))) →
    (∀ i≤4*L,(match (after remaining).1.work.tape (1,D0+Int.ofNat i) with
      | some (.inr w)=>some (recordLeft w)
      | _=>none)=some (decide (i=0))) →
    openingPaid+bill (firstData 0)≤(startupConstant+firstBill+(if failed then endingBill else 0))*L →
    (∀ j,0<j→j<cut→bill (firstData j)≤
      if failed then (movingBill+endingBill+lateBill)*L
      else movingBill*m+(if j+1=slots then endingBill*L else 0)) →
    (∀ j<remaining,bill (lastData j)≤lateBill*L) →
    (failed=true→TexOriginalPhysicalNodeGap source epochStart s row) →
    TexActualVirtualStationaryColumns L read marked (fun i=>c.tapeB (D0+Int.ofNat i.val)) (before 0).2 (before 0).2 →
    TexActualVirtualStationaryColumns L read marked (fun i=>finish.tapeB (D0+Int.ofNat i.val)) (before 0).2 (after remaining).2 →
    TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last
      permanentA stationaryB recordLeft epochStart price row s K SB A1 Bp c (before 0).2
      ctrl ordinal coin cursor latch ownsA ownsB := by
  intro P start lastState State X D L slots m D0 remaining Work headerObserve fence edge firstBill movingBill endingBill lateBill bill
    before after firstData lastData positive cutPos cutLe priceExact suffixFailed seam reached finalReturn openingWork openingQuiet openingFence
    openingAvoid firstEdges lastEdges openingKeep closingLeft firstBound prefixBill suffixBill failureGap inColumns outColumns
  let path:=fun (j:Nat)=>if j≤cut then before j else after (j-cut)
  let data:=fun (j:Nat)=>if j<cut then firstData j else lastData (j-cut)
  obtain ⟨firstPath,lastPath,firstDatum,lastDatum,joined,_firstClock,_clockSplit⟩:=
    texActualAttainedCausalPathSpliceMaterial cut remaining before after firstData lastData edge seam firstEdges lastEdges
  have widthIndex : cut+remaining=slots := by
    dsimp [remaining]
    omega
  have pathOrigin : path 0=before 0 := firstPath 0 (Nat.zero_le _)
  have pathEnd : path slots=after remaining := by
    rw [←widthIndex]
    exact lastPath remaining
  have edges (j:Nat) (hj:j<slots) : edge j (path j) (path (j+1)) (data j) :=
    joined j (by omega)
  have arityTwo : 2≤slots := by
    have pos : 1≤decrement s := decrement_at_least (by omega) (by omega)
    change 2^1≤2^decrement s
    exact Nat.pow_le_pow_right (by decide : 0<2) pos
  have width : slots*m=L :=
    (texActualStrictChildScaleAndDateMaterial s row 0 epochStart positive).2.2.1
  have firstPrice : openingPaid+bill (data 0)≤(startupConstant+firstBill+(if failed then endingBill else 0))*L := by
    have datumZero : data 0=firstData 0:=firstDatum 0 cutPos
    rw [datumZero]
    exact firstBound
  have otherPrice (j:Nat) (pos:0<j) (live:j<slots) : bill (data j)≤
      if failed then (movingBill+endingBill+lateBill)*L
      else movingBill*m+(if j+1=slots then endingBill*L else 0) := by
    by_cases early:j<cut
    · have datumEarly : data j=firstData j:=firstDatum j early
      rw [datumEarly]
      exact prefixBill j pos early
    · let l:=j-cut
      have index:cut+l=j := by dsimp [l]; omega
      have lateLive:l<remaining := by omega
      have failNow:failed=true:=suffixFailed (by omega)
      have datumAt : data j=lastData l := by rw [←index]; exact lastDatum l
      rw [datumAt,failNow]
      exact (suffixBill l lateLive).trans (Nat.mul_le_mul_right L (by omega))
  have parentBound : openingPaid+clockSum (fun j=>bill (data j)) slots≤price*(L+if failed then slots*L else 0) := by
    rw [priceExact]
    exact texActualMeasuredCausalParentTariffSumMaterial k K blocks startupConstant slots L m openingPaid failed arityTwo width data firstPrice otherPrice
  have paidPos : 0<openingPaid+(clockSum (fun j=>bill (data j)) slots+clockSum (fun j=>(data j).childPaid) slots) := by
    have base : 0<clockSum (fun j=>bill (data j)) slots := by
      have slotsPos:0<slots:=by omega
      let n:=slots-1
      have slotEq:slots=n+1:=by dsimp [n]; omega
      rw [slotEq,clockSum]
      dsimp only [bill]
      omega
    omega
  have finalAt : (path slots).1=lastState := (congrArg Prod.fst pathEnd).trans reached
  have opened : Work openingPaid start=some ((path 0).1,openingRows) := by rw [pathOrigin]; exact openingWork
  have kept : ∀ i≤4*L,stationaryB ((path 0).1.work.tape (1,D0+Int.ofNat i))=
      stationaryB (start.work.tape (1,D0+Int.ofNat i)) := by rw [pathOrigin]; exact openingKeep
  have closed : ∀ i≤4*L,(match (path slots).1.work.tape (1,D0+Int.ofNat i) with
      | some (.inr w)=>some (recordLeft w)
      | _=>none)=some (decide (i=0)) := by rw [pathEnd]; exact closingLeft
  have inActual : TexActualVirtualStationaryColumns L read marked
      (fun i=>c.tapeB (D0+Int.ofNat i.val)) (path 0).2 (path 0).2 := by rw [pathOrigin]; exact inColumns
  have outActual : TexActualVirtualStationaryColumns L read marked
      (fun i=>finish.tapeB (D0+Int.ofNat i.val)) (path 0).2 (path slots).2 := by rw [pathOrigin,pathEnd]; exact outColumns
  have actual:=texActualPositiveEndpointFromAttainedCausalSlotsMaterial
    S zero returned launch high unit source coins read marked token first last
    permanentA stationaryB recordLeft epochStart price row s K SB openingPaid A1 Bp failed c finish ctrl virt ordinal coin cursor ord co cur
    latch lat ownsA ownsB openingRows (fun j=>(path j).1) (fun j=>(path j).2) data
    positive finalAt finalReturn paidPos opened openingQuiet openingFence openingAvoid
    (fun j hj=>(edges j hj).1) (fun j hj=>(edges j hj).2.1) (fun j hj=>(edges j hj).2.2.1)
    (fun j hj=>(edges j hj).2.2.2.1) (fun j hj=>(edges j hj).2.2.2.2.2.1)
    kept (fun j hj=>(edges j hj).2.2.2.2.2.2) closed (fun j hj=>(edges j hj).2.2.2.2.1)
    parentBound failureGap inActual outActual
  rw [pathOrigin] at actual
  exact actual

end TwoTapes.Physical.Preparation
