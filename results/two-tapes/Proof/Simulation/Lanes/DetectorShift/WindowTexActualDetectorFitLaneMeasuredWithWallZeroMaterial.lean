module
public import WindowTexActualDetectorFitLaneMeasured
public import WindowTexActualDetectorFitBoundariesThenScan
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One actual per-lane fit test from attained W-high. The
saved prefix is physically recovered from the tape, the
selected comparison guide is cleared then reauthored on
the real boundaries, and the actual head mark is scanned.
Both distinct terminal controls are genuinely unhit before
the final paid row. No window is shifted. -/
theorem texActualDetectorFitLaneMeasuredWithWallZeroMaterial {p hRaw b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (low high : Fin ((2*TexOriginalDirectDonorA p hRaw))→Bool)
    (lowFactors : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→low x=low y)
    (highFactors : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→high x=high y)
    (c : Configuration 2 ((2*TexOriginalDirectDonorA p hRaw)) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b))
    (entry : c.state=0) (W : Int) (m used h : Nat) (mp : 0<m) (fit : used≤m) (hBound : h≤6*m)
    (atWall : c.headB=W+Int.ofNat (6*m))
    (ruler : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i); low w=decide (i=0) ∧ high w=decide (i+1=m))
    (savedLeft : ∀ i≤m+1,texEpochRecordLeftRead hg (c.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1))
    (saved : ∀ i<m,(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (c.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) lane).2=decide (i<used))
    (wall : ∀ z,W+Int.ofNat (6*m)≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (wallChart : ∀ i≤6*m,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (left : ∀ i≤6*m,texEpochRecordLeftRead hg (c.tapeB (W+Int.ofNat i))=decide (i=0))
    (mark : ∀ i≤6*m,(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (c.tapeB (W+Int.ofNat i))) lane).2=decide (i=h))
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ z,W≤z→z≤W+Int.ofNat (8*m)→ ownsB z)
    (grant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let seek:=texOriginalActualSavedLeftSeekRows (a:=(2*TexOriginalDirectDonorA p hRaw)) hg
    let restore:=phaseSpliceTable (texActualDetectorSignedCaptureTable (h:=hRaw) hp hd hh hr E lane hg false high)
      (signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexActualDetectorRawB p b) low .left .stay false) (1:Fin 2) (0:Fin 2)
    let first:=phaseSpliceTable seek restore (1:Fin 2) (0:Fin 4)
    let rewind:=taggedSeekTable .b .reverse (fun _ : Fin ((2*TexOriginalDirectDonorA p hRaw))=>false)
      (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
    let second:=phaseSpliceTable first rewind (phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))) (0:Fin 2)
    let clear:=texEpochClearSelectedStationaryGuideTable (a:=(2*TexOriginalDirectDonorA p hRaw)) (b:=TexActualDetectorRawB p b) D hg lane
    let inlet:=phaseSpliceTable second clear (phaseSpliceNewMode 6 (1:Fin 2)) (0:Fin 2)
    let valid:=fun w=>(texEpochIncomingSlotDatum hp E w lane).2
    let pair:=signedRulerSweepPair (b:=TexEpochRecordGuideSize r*TexActualDetectorRawB p b) low high .right .stay true false
    let two:=phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4)
    let prefixBank:=phaseSpliceTable (texOriginalWindowFitPrefixWalkRows (b:=TexEpochRecordGuideSize r*TexActualDetectorRawB p b) valid high)
      (signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexActualDetectorRawB p b) low .left .stay false) (1:Fin 2) (0:Fin 2)
    let stamp:=texOriginalActualFitBoundaryRows (a:=(2*TexOriginalDirectDonorA p hRaw)) D hg lane
    let travelLow:=phaseSpliceTable two prefixBank (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin 4)
    let lower:=phaseSpliceTable travelLow stamp (phaseSpliceNewMode 8 (phaseSpliceNewMode 2 (1:Fin 2))) (0:Fin 2)
    let travelHigh:=phaseSpliceTable lower two (phaseSpliceNewMode 12 (1:Fin 2)) (0:Fin 8)
    let author:=phaseSpliceTable travelHigh stamp (phaseSpliceNewMode 14 (phaseSpliceNewMode 4 (3:Fin 4))) (0:Fin 2)
    let rewind2:=taggedSeekTable .b .reverse (fun _ : Fin ((2*TexOriginalDirectDonorA p hRaw))=>false) (texEpochRecordLeftRead hg)
    let boundary:=phaseSpliceTable author rewind2 (phaseSpliceNewMode 22 (1:Fin 2)) (0:Fin 2)
    let endpoint:=fun w=>texEpochLaneGuideRead D hg w lane.castSucc
    let logicalHead:=fun w=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) lane).2
    let wallRead:=fun w=>texEpochLaneGuideRead D hg w (Fin.last k)
    let scan:=texOriginalActualFitLiteralRows (a:=(2*TexOriginalDirectDonorA p hRaw)) endpoint logicalHead wallRead
    let test:=phaseSpliceTable boundary scan (phaseSpliceNewMode 24 (1:Fin 2)) (0:Fin 8)
    let T:=phaseSpliceTable inlet test (phaseSpliceNewMode 8 (1:Fin 2)) 0
    let inletPaid:=(m+2)+(m+m)+(2*m+1)+(6*m+1)
    let testPaid:=(m+m+(m+m))+(m+m)+1+(m+m+(m+m))+1+(4*m+used+1)+(6*m+1)
    let paid:=inletPaid+testPaid
    let R:=run T (phaseSpliceOldCfg 34 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 c))))
    let y:=R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 10 (phaseSpliceNewMode 26 (6:Fin 8)) ∧
      (R t).state≠phaseSpliceNewMode 10 (phaseSpliceNewMode 26 (7:Fin 8))) ∧
    y.state=phaseSpliceNewMode 10 (phaseSpliceNewMode 26 (if 2*m+used≤h∧h≤4*m+used then 7 else 6:Fin 8)) ∧
    y.headA=c.headA ∧ y.headB=W+Int.ofNat (6*m) ∧
    (∀ i<m,texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) lane=
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (c.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) lane) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ z,∀ j,j≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,z<W∨W+Int.ofNat (6*m)<z→y.tapeB z=c.tapeB z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧ paid≤40*m ∧
    texEpochLaneGuideRead D hg (y.tapeB (W+Int.ofNat (6*m))) lane.castSucc=false := by
  intro seek restore first rewind second clear inlet valid pair two prefixBank stamp travelLow lower travelHigh author rewind2 boundary
    endpoint logicalHead wallRead scan test T inletPaid testPaid paid R y
  obtain ⟨inEarly,inState,inA,inB,inPrefix,inDatum,inProtected,inOtherA,inZero,inFields,inOff,inVisits⟩ :=
    texActualDetectorFitRestoresSavedAndClearsWindow hp hd hh hr hg D E lane low high lowFactors highFactors c entry W m used mp fit atWall
      ruler savedLeft saved wall left ownsA ownsB writesA writesB leaseA leaseB grant
  let inletSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 c))
  let inletStop:=run inlet inletSeed inletPaid
  have measured : TexOriginalMeasuredWriteBank inlet inletSeed inletPaid inletStop ownsA ownsB := by
    refine ⟨?_,rfl,inVisits⟩
    rw [show inletStop.state=phaseSpliceNewMode 8 (1:Fin 2) from inState]; exact inEarly
  let x:=phaseSpliceView (0:Fin 2) inletStop
  have hiNe : (Fin.last k : Fin (k+1))≠lane.castSucc := by
    intro eq; have v:=congrArg Fin.val eq; have l:=lane.isLt; change k=lane.val at v; omega
  obtain ⟨testEarly,testMode,testA,testB,testTape,testMarks,testOff,testOther,testLeft,testRaw,testVisits⟩ :=
    texActualDetectorFitBoundariesThenScan hp hd hh hr hg D E lane low high x rfl W m used h mp fit hBound inB
      (fun i hi=>by rw [show x.headA=c.headA from inA]; exact inPrefix i hi) inZero
      (fun i hi=>((inFields _).2.2 _ hiNe).trans (wallChart i hi))
      (fun i hi=>(inFields _).2.1.trans (left i hi))
      (fun i hi => by
        change (texActualDetectorRawBLaneWord hp hd hh hr E
          (stationarySlotOld (texEpochRecordGuidePos hg) (inletStop.tapeB (W+Int.ofNat i))) lane).2=decide (i=h)
        rw [(inFields (W+Int.ofNat i)).1]
        exact mark i hi)
      ownsA ownsB writesB (fun i hi=>by rw [show x.headA=c.headA from inA]; exact (leaseA i hi).1)
      (fun i hi=>leaseB _ (by
        change W≤W+(i:Int)
        have nn : 0≤(i:Int) := Int.natCast_nonneg i
        omega) (by
        change W+(i:Int)≤W+((8*m:Nat):Int)
        omega)) grant
  let testStop:=run test (phaseSpliceView (0:Fin 34) inletStop) testPaid
  have testMeasured : TexOriginalMeasuredWriteBank test (phaseSpliceView (0:Fin 34) inletStop) testPaid testStop ownsA ownsB := by
    refine ⟨?_,rfl,testVisits⟩
    rw [show testStop.state=phaseSpliceNewMode 26 (if 2*m+used≤h∧h≤4*m+used then 7 else 6) from testMode]
    intro t ht
    by_cases pass:2*m+used≤h∧h≤4*m+used
    · rw [ite_eq_left pass]; exact (testEarly t ht).2
    · rw [ite_eq_right pass]; exact (testEarly t ht).1
  have joined:=texOriginalMeasuredWriteBankAppend inlet test inletSeed inletStop (0:Fin 34) testStop inletPaid testPaid
    (by dsimp [testPaid]; omega) ownsA ownsB measured testMeasured
  rw [show inletStop.state=phaseSpliceNewMode 8 (1:Fin 2) from inState] at joined
  have endExact : y=phaseSpliceNewCfg 10 testStop := joined.atStop
  obtain ⟨pre,post⟩:=runPhaseSpliceAtFirst inlet test (phaseSpliceNewMode 8 (1:Fin 2)) (0:Fin 34) inletSeed inletPaid inState inEarly
  have stopTape : testStop.tapeA=inletStop.tapeA := testTape
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,joined.visits,?_,?_⟩
  · intro t ht
    by_cases before:t≤inletPaid
    · have preR : R t=phaseSpliceOldCfg 34 (run inlet inletSeed t) := pre t before
      rw [preR]
      have small : (run inlet inletSeed t).state.val<10 := (run inlet inletSeed t).state.isLt
      constructor
      · intro eq
        have v : (run inlet inletSeed t).state.val=42 := congrArg Fin.val eq
        omega
      · intro eq
        have v : (run inlet inletSeed t).state.val=43 := congrArg Fin.val eq
        omega
    · let i:=t-inletPaid
      have time:t=inletPaid+(i-1+1) := by dsimp [i]; omega
      have il:i<testPaid := by dsimp [i,paid] at *; omega
      have postR : R (inletPaid+(i-1+1))=
        phaseSpliceNewCfg 10 (run test (phaseSpliceView (0:Fin 34) (run inlet inletSeed inletPaid)) (i-1+1)) :=
        post (i-1)
      rw [time,postR,show i-1+1=i by dsimp [i]; omega]
      constructor
      · intro eq
        apply (testEarly i il).1
        apply Fin.ext
        change (run test (phaseSpliceView (0:Fin 34) inletStop) i).state.val=32
        have v : 10+(run test (phaseSpliceView (0:Fin 34) inletStop) i).state.val=42 := congrArg Fin.val eq
        omega
      · intro eq
        apply (testEarly i il).2
        apply Fin.ext
        change (run test (phaseSpliceView (0:Fin 34) inletStop) i).state.val=33
        have v : 10+(run test (phaseSpliceView (0:Fin 34) inletStop) i).state.val=43 := congrArg Fin.val eq
        omega
  · rw [endExact]; exact congrArg (phaseSpliceNewMode 10) testMode
  · rw [endExact]; exact testA.trans inA
  · rw [endExact]; exact testB
  · intro i hi
    rw [endExact]
    change texEpochIncomingSlotDatum hp E (testStop.tapeA (c.headA+Int.ofNat i)) lane=_
    rw [stopTape]
    exact inDatum i hi
  · intro z
    rw [endExact]
    change texEpochIncomingSlotProtected hp (testStop.tapeA z)=_
    rw [stopTape]
    exact inProtected z
  · intro j hj z
    rw [endExact]
    change texEpochIncomingSlotDatum hp E (testStop.tapeA z) j=_
    rw [stopTape]
    exact inOtherA j hj z
  · intro z j hj; rw [endExact]; exact (testOther z j hj).trans ((inFields z).2.2 j hj)
  · intro z; rw [endExact]; exact (testLeft z).trans ((inFields z).2.1)
  · intro z; rw [endExact]; exact (testRaw z).trans ((inFields z).1)
  · intro z away
    rw [endExact]
    have inside (i : Nat) (hi : i≤6*m) : W≤W+Int.ofNat i ∧ W+Int.ofNat i≤W+Int.ofNat (6*m) := by
      change W≤W+(i:Int) ∧ W+(i:Int)≤W+((6*m:Nat):Int)
      have nn : 0≤(i:Int) := Int.natCast_nonneg i
      constructor <;> omega
    have a : z≠W+Int.ofNat (2*m+used) := by
      intro eq
      rw [eq] at away
      obtain ⟨lo,hi⟩:=inside (2*m+used) (by omega)
      exact away.elim (not_lt_of_ge lo) (not_lt_of_ge hi)
    have b : z≠W+Int.ofNat (4*m+used) := by
      intro eq
      rw [eq] at away
      obtain ⟨lo,hi⟩:=inside (4*m+used) (by omega)
      exact away.elim (not_lt_of_ge lo) (not_lt_of_ge hi)
    exact (testOff z a b).trans (inOff z away)
  · dsimp [paid,inletPaid,testPaid]; omega

  · rw [endExact]
    have hit:=testMarks (6*m) (Nat.le_refl _)
    have no:¬(6*m=2*m+used∨6*m=4*m+used):=by omega
    exact hit.trans (decide_eq_false no)

end TwoTapes.Physical.Preparation
