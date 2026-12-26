module
public import WindowTexActualMovingInverseAndHeadSeekMaterial
public import WindowTexActualMovingOrientedIncomingLaneMaterial
public import WindowTexActualMovingLaneReanchorsMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Concrete local sign-specific incoming bank. This is installed
twice in the same finite controller (read-positive/read-negative
routing), never selected by arbitrary external data. -/
def texActualMovingOrientedIncomingBranchTableMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (low high slotLow : Fin (TexActualSuccessShiftA p a)→Bool) :
    Table (((lane.val+2)+8)+2+12+4) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let j := lane.val
  let inversePair := signedRulerSweepPair (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) low high .left .stay true false
  let inverse := phaseSpliceTable (texActualSignReserveFixedWalkLeft (a:=TexActualSuccessShiftA p a)
    (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) j)
    (phaseSpliceTable inversePair inversePair (3:Fin 4) (0:Fin 4)) (Fin.last (j+1)) (0:Fin 8)
  let head := fun w=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) lane).2
  let headSeek := taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) head
  let find := phaseSpliceTable inverse headSeek (phaseSpliceNewMode (j+2) (phaseSpliceNewMode 4 (3:Fin 4))) (0:Fin 2)
  let pair := signedRulerSweepPair (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    low high (texActualDetectorCaptureMotion (!reverse)) .stay true false
  let author := phaseSpliceTable (phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4))
    (texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane true)
    (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin 2)
  let stage := phaseSpliceTable author
    (texActualDetectorSignedCaptureTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr E lane hg reverse (texEpochSlotOneWindowCap (p:=p) (a:=a)))
    (phaseSpliceNewMode 8 (1:Fin 2)) (0:Fin 2)
  let receive := phaseSpliceTable find stage (phaseSpliceNewMode ((j+2)+8) (1:Fin 2)) (0:Fin 12)
  let home := phaseSpliceTable
    (signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) slotLow .left .stay false)
    (texActualMovingWHighRightRows (a:=TexActualSuccessShiftA p a)
      (fun w=>texEpochLaneGuideRead D hg w (Fin.last k)))
    (1:Fin 2) (0:Fin 2)
  phaseSpliceTable receive home (phaseSpliceNewMode (((j+2)+8)+2) (phaseSpliceNewMode 10 (1:Fin 2))) (0:Fin 4)

/-- Completed incoming lane physical proof from real sign cell.
The physical branch is selected by the outer actual sign-read
mount. The inverse returns to W-high without reading other sign
cells, then actual W-only logical head seek, actual signed cue
author/capture, and actual current slot-low/W-high return. This
locally preserves every earlier lane's tuple/cue and parent sign.
No recursive control remembers the sign. -/
theorem texActualMovingOrientedIncomingBranchMeasuredMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (low high slotLow : Fin (TexActualSuccessShiftA p a)→Bool)
    (slotFactor : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→slotLow x=slotLow y)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (W center : Int) (m h : Nat) (mp : 0<m)
    (v : TexActualVirtualRecordMaterial k g) (within : 2*m≤h ∧ h≤4*m)
    (atSign : c.headB=W+Int.ofNat (8*m+1+lane.val))
    (headValue : texActualOrientedWindowColumnMaterial center m reverse h=v.head lane)
    (wChart : ∀ i≤6*m,texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) lane=
      (v.data lane (texActualOrientedWindowColumnMaterial center m reverse i),decide (texActualOrientedWindowColumnMaterial center m reverse i=v.head lane)))
    (short : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i); low w=decide (i=0) ∧ high w=decide (i+1=m))
    (slotChart : ∀ i≤4*m,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (cap : ∀ i≤4*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=4*m))
    (wallChart : ∀ i≤6*m,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (spanLease : ∀ z,W≤z→z≤c.headB→ ownsB z)
    (grant : writesB (W+Int.ofNat (if reverse then h+2*m else h-2*m))) :
    let j := lane.val
    let T := texActualMovingOrientedIncomingBranchTableMaterial hp hd hh hr hg D E lane reverse low high slotLow
    let seed : Configuration (((j+2)+8)+2+12+4) (TexActualSuccessShiftA p a) _ :=
      ⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let d := j+1+(m+m+(m+m))+(6*m-h+1)
    let cue := W+Int.ofNat (if reverse then h+2*m else h-2*m)
    let far := texActualDetectorCaptureAddress reverse cue (4*m)
    let paid := d+(4*m+1+(4*m+1))+(4*m+1+((W+Int.ofNat (6*m)-far).toNat+1))
    let R := run T seed
    let y := R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode ((((j+2)+8)+2)+12) (phaseSpliceNewMode 2 (1:Fin 2))) ∧
    y.state=phaseSpliceNewMode ((((j+2)+8)+2)+12) (phaseSpliceNewMode 2 (1:Fin 2)) ∧
    y.headA=c.headA ∧ y.headB=W+Int.ofNat (6*m) ∧
    texEpochLaneGuideRead D hg (y.tapeB cue) lane.castSucc=true ∧
    (∀ i≤4*m,texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) lane=
      (v.data lane (v.head lane+Int.ofNat i-Int.ofNat (2*m)),decide (i=2*m))) ∧
    (∀ z,z≠cue→y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ i,i≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB z) i=texEpochLaneGuideRead D hg (c.tapeB z) i) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ i≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) i=texEpochIncomingSlotDatum hp E (c.tapeA z) i) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro j T seed d cue far paid R y
  let inversePair := signedRulerSweepPair (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) low high .left .stay true false
  let inverse := phaseSpliceTable (texActualSignReserveFixedWalkLeft (a:=TexActualSuccessShiftA p a)
    (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) j)
    (phaseSpliceTable inversePair inversePair (3:Fin 4) (0:Fin 4)) (Fin.last (j+1)) (0:Fin 8)
  let head := fun w=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) lane).2
  let headSeek := taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) head
  let find := phaseSpliceTable inverse headSeek (phaseSpliceNewMode (j+2) (phaseSpliceNewMode 4 (3:Fin 4))) (0:Fin 2)
  let pair := signedRulerSweepPair (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    low high (texActualDetectorCaptureMotion (!reverse)) .stay true false
  let author := phaseSpliceTable (phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4))
    (texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane true)
    (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin 2)
  let stage := phaseSpliceTable author
    (texActualDetectorSignedCaptureTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr E lane hg reverse (texEpochSlotOneWindowCap (p:=p) (a:=a)))
    (phaseSpliceNewMode 8 (1:Fin 2)) (0:Fin 2)
  let receive := phaseSpliceTable find stage (phaseSpliceNewMode ((j+2)+8) (1:Fin 2)) (0:Fin 12)
  let home := phaseSpliceTable
    (signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) slotLow .left .stay false)
    (texActualMovingWHighRightRows (a:=TexActualSuccessShiftA p a)
      (fun w=>texEpochLaneGuideRead D hg w (Fin.last k)))
    (1:Fin 2) (0:Fin 2)
  have shortLease (i : Nat) (hi : i<m) : ownsA (c.headA+Int.ofNat i) := (leaseA i (by omega)).1
  have wLease (i : Nat) (hi : i≤6*m) : ownsB (W+Int.ofNat i) := by
    apply spanLease
    · change W≤W+(i:Int)
      omega
    · rw [atSign]
      change W+(i:Int)≤W+((8*m+1+lane.val:Nat):Int)
      omega
  have back := texActualMovingSignReturnsToWHighMaterial low high c entry W m j mp atSign short ownsA ownsB shortLease
    (fun z lo hi=>spanLease z (by change W+((6*m:Nat):Int)≤z at lo; omega) hi)
  let x : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
    ⟨0,c.tapeA,c.tapeB,c.headA,W+Int.ofNat (6*m)⟩
  have park : ownsA c.headA := by simpa using shortLease 0 mp
  let single : TexActualVirtualRecordMaterial 1 g := ⟨fun _=>v.data lane,fun _=>v.head lane⟩
  let ctr : Fin 1 →Int := fun _=>center
  let rev : Fin 1 →Bool := fun _=>reverse
  let getD := fun (w : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (_ : Fin 1)=>(texActualDetectorRawBLaneWord hp hd hh hr E
    (stationarySlotOld (texEpochRecordGuidePos hg) w) lane).1
  let getM := fun (w : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (_ : Fin 1)=>(texActualDetectorRawBLaneWord hp hd hh hr E
    (stationarySlotOld (texEpochRecordGuidePos hg) w) lane).2
  have chart1 : TexActualSignedWindowChartMaterial W m ctr rev getD getM x single := by
    intro i ib l
    change (texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) lane).1=
      v.data lane (texActualOrientedWindowColumnMaterial center m reverse i) ∧
      (texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) lane).2=
      decide (texActualOrientedWindowColumnMaterial center m reverse i=v.head lane)
    exact ⟨congrArg Prod.fst (wChart i ib),congrArg Prod.snd (wChart i ib)⟩
  have head1 : texActualSignedWindowColumnMaterial ctr rev m h (0:Fin 1)=single.head 0 := headValue
  have headRun := texActualMovingWHeadSeekMaterial getD getM x rfl W m h ctr rev (0:Fin 1) single
    (by omega) rfl head1 chart1 ownsA ownsB park wLease
  let inverseSeed : Configuration ((j+2)+8) (TexActualSuccessShiftA p a) _ := ⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
  have findRun := readOnlyBankAppend inverse headSeek inverseSeed (j+1+(m+m+(m+m))) (6*m-h+1)
    (phaseSpliceNewMode (j+2) (phaseSpliceNewMode 4 (3:Fin 4))) (0:Fin 2) (1:Fin 2)
    c.headA (W+Int.ofNat (6*m)) c.headA (W+Int.ofNat h) ownsA ownsB back headRun (Nat.succ_pos _)
  let found : Configuration ((j+2)+8+2) (TexActualSuccessShiftA p a) _ :=
    ⟨phaseSpliceNewMode ((j+2)+8) (1:Fin 2),c.tapeA,c.tapeB,c.headA,W+Int.ofNat h⟩
  have actualFind : TexOriginalMeasuredWriteBank find (phaseSpliceOldCfg 2 inverseSeed) d found ownsA ownsB :=
    ⟨findRun.1,findRun.2.1,findRun.2.2⟩
  let inlet := phaseSpliceView (0:Fin 2) found
  obtain ⟨early,mode,atA,atB,cueTrue,data,outside,other,leftHeld,rawHeld,keptProtected,otherA,visits⟩ :=
    texActualMovingOrientedIncomingLaneMaterial hp hd hh hr hg D E lane reverse low high inlet rfl W center m h mp v within rfl
      headValue wChart short cap ownsA ownsB writesA writesB leaseA wLease grant
  let n := 4*m+1+(4*m+1)
  let stepSeed := phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 inlet)))
  let stageStop := run stage stepSeed n
  have measuredStage : TexOriginalMeasuredWriteBank stage (phaseSpliceView (0:Fin 12) found) n stageStop ownsA ownsB := by
    refine ⟨?_,rfl,visits⟩
    rw [show stageStop.state=phaseSpliceNewMode 10 (1:Fin 2) from mode]
    exact early
  have join := texOriginalMeasuredWriteBankAppend find stage (phaseSpliceOldCfg 2 inverseSeed) found (0:Fin 12)
    stageStop d n (by dsimp [n]; omega) ownsA ownsB actualFind measuredStage
  let x2 := phaseSpliceView (0:Fin 2) stageStop
  have x2A : x2.headA=c.headA+Int.ofNat (4*m) := atA
  have x2B : x2.headB=far := atB
  have x2Range : W≤x2.headB ∧ x2.headB≤W+Int.ofNat (6*m) := by
    rw [x2B]
    dsimp [far,cue]
    cases reverse
    · change W≤W+((h-2*m:Nat):Int)+((4*m:Nat):Int) ∧ W+((h-2*m:Nat):Int)+((4*m:Nat):Int)≤W+((6*m:Nat):Int)
      omega
    · change W≤W+((h+2*m:Nat):Int)-((4*m:Nat):Int) ∧ W+((h+2*m:Nat):Int)-((4*m:Nat):Int)≤W+((6*m:Nat):Int)
      omega
  have aNow (i : Nat) (hi : i≤4*m) : slotLow (x2.tapeA (c.headA+Int.ofNat i))=decide (i=0) :=
    (slotFactor _ _ (keptProtected _)).trans (slotChart i hi)
  have wNow (z : Int) (lo : x2.headB≤z) (hi : z≤W+Int.ofNat (6*m)) :
      texEpochLaneGuideRead D hg (x2.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)) := by
    have different : (Fin.last k : Fin (k+1))≠lane.castSucc := by
      intro eq
      have val := congrArg Fin.val eq
      have bound := lane.isLt
      change k=lane.val at val
      omega
    have held : texEpochLaneGuideRead D hg (x2.tapeB z) (Fin.last k)=texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k) := other z _ different
    rw [held]
    let i := (z-W).toNat
    have eq : (i:Int)=z-W := Int.toNat_of_nonneg (by have left := x2Range.1; omega)
    have ib : i≤6*m := by
      change z≤W+((6*m:Nat):Int) at hi
      omega
    have pose : z=W+Int.ofNat i := by change z=W+(i:Int); omega
    rw [pose,wallChart i ib]
    apply decide_eq_decide.mpr
    change i=6*m ↔ W+(i:Int)=W+((6*m:Nat):Int)
    omega
  have tail := texActualMovingLaneReanchorsMaterial slotLow (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
    x2 rfl c.headA W m mp x2A x2Range aNow wNow ownsA ownsB (fun i hi=>(leaseA i hi).1)
    (fun z lo hi=>spanLease z lo (by rw [atSign]; change z≤W+((8*m+1+lane.val:Nat):Int); change z≤W+((6*m:Nat):Int) at hi; omega))
  obtain ⟨homeRun,_⟩ := tail
  let tailPaid := 4*m+1+((W+Int.ofNat (6*m)-far).toNat+1)
  rw [x2B] at homeRun
  let finish : Configuration 4 (TexActualSuccessShiftA p a) _ :=
    ⟨phaseSpliceNewMode 2 (1:Fin 2),stageStop.tapeA,stageStop.tapeB,c.headA,W+Int.ofNat (6*m)⟩
  have measuredHome : TexOriginalMeasuredWriteBank home (phaseSpliceView (0:Fin 4) (phaseSpliceNewCfg (((j+2)+8)+2) stageStop))
      tailPaid finish ownsA ownsB := ⟨homeRun.1,homeRun.2.1,homeRun.2.2⟩
  have complete := texOriginalMeasuredWriteBankAppend receive home
    (phaseSpliceOldCfg 12 (phaseSpliceOldCfg 2 inverseSeed)) (phaseSpliceNewCfg (((j+2)+8)+2) stageStop)
    (0:Fin 4) finish (d+n) tailPaid (by dsimp [tailPaid]; omega) ownsA ownsB join measuredHome
  have stageMode : (phaseSpliceNewCfg (((j+2)+8)+2) stageStop).state=
    phaseSpliceNewMode (((j+2)+8)+2) (phaseSpliceNewMode 10 (1:Fin 2)) :=
      congrArg (phaseSpliceNewMode (((j+2)+8)+2)) mode
  rw [stageMode] at complete
  have bill : paid=d+n+tailPaid := rfl
  have endExact : y=phaseSpliceNewCfg ((((j+2)+8)+2)+12) finish := by
    change R paid=_
    rw [bill]
    exact complete.atStop
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht; exact complete.first t (by rwa [←bill])
  · rw [endExact]
    rfl
  · rw [endExact]
    rfl
  · rw [endExact]
    rfl
  · rw [endExact]; exact cueTrue
  · intro i hi; rw [endExact]; exact data i hi
  · intro z hz; rw [endExact]; exact outside z hz
  · intro z i hi; rw [endExact]; exact other z i hi
  · intro z; rw [endExact]; exact leftHeld z
  · intro z; rw [endExact]; exact rawHeld z
  · intro z; rw [endExact]; exact keptProtected z
  · intro i hi z; rw [endExact]; exact otherA i hi z
  · intro t ht; exact complete.visits t (by rwa [←bill])

end TwoTapes.Physical.Preparation
