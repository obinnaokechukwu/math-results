module
public import WindowTexActualEpochSavePreparedIncomingWithSavedLeft
public import WindowTexOriginalActualActiveStageFindsNear
public import WindowTexActualDetectorParkedReverse
public import WindowTexActualSuccessShiftPrimitiveRows
public import WindowTexActualSuccessShiftCapPairMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected saver plus the two real bounded home seeks.
The shared marker remains true; the B-high search is confined
to the saved band and W-high, never the sign reserve. Both
heads return to the real same active slot and W-high. -/
theorem texOriginalActualMovingSaverLane {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (lo hi : Fin (TexActualSuccessShiftA p a)→Bool) (filler : Fin g)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (W : Int) (m used : Nat) (mp : 0<m) (fit : used≤m)
    (atWall : c.headB=W+Int.ofNat (6*m))
    (chart : ∀ i<m,let x:=c.tapeA (c.headA+Int.ofNat i); lo x=decide (i=0)∧hi x=decide (i+1=m)∧
      (texEpochIncomingSlotDatum hp E x lane).2=decide (i<used))
    (wallChart : ∀ z,W+Int.ofNat (6*m)≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (ownsA ownsB writesB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ z,W+Int.ofNat (6*m)≤z→z≤W+Int.ofNat (8*m)→ ownsB z)
    (save : ∀ i<m,writesB (W+Int.ofNat (7*m+1)+Int.ofNat i)) :
    let first:=signedRulerSweepPair lo hi .right .stay true false
    let one:=signedRulerDriveTable (fun (_:Fin (TexActualSuccessShiftA p a))=>true) .stay .right true
    let inlet:=phaseSpliceTable first one (3:Fin 4) (0:Fin 2)
    let marker:=texOriginalActualSavedLeftRows (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) hg true
    let raw:=texOriginalSaveIncomingLaneTable hp hd hh hr E lane
      (fun w=>(texEpochIncomingSlotDatum hp E w lane).1)
      (fun w=>(texEpochIncomingSlotDatum hp E w lane).2) hi filler
    let writer:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) raw
    let follow:=phaseSpliceTable marker writer (1:Fin 2) (0:Fin 2)
    let saver:=phaseSpliceTable inlet follow (5:Fin 6) (0:Fin 4)
    let aHome:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) lo .left .stay false
    let bHome:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false)
      (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
    let firstHome:=phaseSpliceTable saver aHome (9:Fin 10) 0
    let T:=phaseSpliceTable firstHome bHome (11:Fin 12) 0
    let seed10:=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 seed10)
    let paid:=(3*m+2)+m+(2*m+1)
    let R:=run T seed
    let y:=R paid
    let S:=W+Int.ofNat (7*m+1)
    let field:=fun w j=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=13 ∧
    y.headA=c.headA ∧ y.headB=c.headB ∧ y.tapeA=c.tapeA ∧ texEpochRecordLeftRead hg (y.tapeB S)=true ∧
    (∀ i<m,field (y.tapeB (S+Int.ofNat i)) lane=
       (if i<used then (texEpochIncomingSlotDatum hp E (c.tapeA (c.headA+Int.ofNat i)) lane).1 else filler,decide (i<used))) ∧
    (∀ j≠lane,∀ z,field (y.tapeB z) j=field (c.tapeB z) j) ∧
    (∀ z,∀ j,texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,z≠S→texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,(∀ i<m,z≠S+Int.ofNat i)→y.tapeB z=c.tapeB z) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) := by
  intro first one inlet marker raw writer follow saver aHome bHome firstHome T seed10 seed paid R y S field
  obtain ⟨cut,sA,sB,sTape,sLeft,sData,sOther,sGuide,sLeftOutside,sOff,sRaw⟩:=
    texEpochActualSavePreparedIncomingWithSavedLeft hp hd hh hr E lane D hg lo hi filler c m used W mp fit entry atWall chart
      ownsA ownsB writesB leaseA (fun i hi=>by
        rw [atWall]
        apply leaseB
        · change W+((6*m:Nat):Int)≤W+((6*m:Nat):Int)+(i:Int)
          omega
        · change W+((6*m:Nat):Int)+(i:Int)≤W+((8*m:Nat):Int)
          omega)
      (fun i hi=>⟨leaseB _ (by change W+((6*m:Nat):Int)≤W+((7*m+1:Nat):Int)+(i:Int); omega)
        (by change W+((7*m+1:Nat):Int)+(i:Int)≤W+((8*m:Nat):Int); omega),save i hi⟩)
  let saved:=run saver seed10 (3*m+2)
  have clock : m+m+1+(1+m)=3*m+2:=by omega
  rw [clock] at cut sA sB sTape sLeft sData sOther sGuide sLeftOutside sOff sRaw
  have hitSave : saved.state=9 := cut.hit
  have measuredSave:TexOriginalMeasuredWriteBank saver seed10 (3*m+2) saved ownsA ownsB:=by
    refine ⟨?_,rfl,cut.visited⟩
    rw [hitSave]
    exact cut.first
  let x:=phaseSpliceView (0:Fin 2) saved
  have addr(i : Nat)(hi:i<m):signedRulerAddress x.headA .left i=c.headA+Int.ofNat (m-1-i):=by
    rw [show x.headA=saved.headA from rfl,sA]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul]
    change c.headA+((m-1:Nat):Int)-(i:Int)=c.headA+((m-1-i:Nat):Int)
    omega
  have seen(i : Nat)(hi:i<m):lo (x.tapeA (signedRulerAddress x.headA .left i))=decide (i+1=m):=by
    rw [addr i hi,show x.tapeA=c.tapeA from sTape]
    exact ((chart _ (by omega)).1).trans (decide_eq_decide.mpr (by omega))
  have aRun:=texOriginalActualStageASeek lo .left x rfl m mp seen ownsA ownsB (cut.visited _ le_rfl).2
    (fun i hi=>by rw [addr i hi]; exact leaseA _ (by omega))
  have aPose:signedRulerAddress x.headA .left (m-1)=c.headA:=by rw [addr _ (by omega)]; simp
  rw [aPose] at aRun
  let aOut : Configuration 2 _ _:=⟨1,saved.tapeA,saved.tapeB,c.headA,saved.headB⟩
  have measuredA:TexOriginalMeasuredWriteBank aHome x m aOut ownsA ownsB:=⟨aRun.1,aRun.2.1,aRun.2.2⟩
  have joinedA:=texOriginalMeasuredWriteBankAppend saver aHome seed10 saved (0:Fin 2) aOut (3*m+2) m mp ownsA ownsB measuredSave measuredA
  rw [hitSave] at joinedA
  let z:=phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 10 aOut)
  have zB:z.headB=W+Int.ofNat (8*m):=by
    change saved.headB=_
    rw [sB]
    change W+((7*m+1:Nat):Int)+((m-1:Nat):Int)=W+((8*m:Nat):Int)
    omega
  have zA:z.headA=c.headA:=rfl
  have left : c.headB≤z.headB := by
    rw [zB,atWall]
    change W+((6*m:Nat):Int)≤W+((8*m:Nat):Int)
    omega
  let mark := fun (w : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))=>texEpochLaneGuideRead D hg w (Fin.last k)
  have bChart (v : Int) (loV : c.headB≤v) (hiV : v≤z.headB) : mark (z.tapeB v)=decide (v=c.headB) := by
    change texEpochLaneGuideRead D hg (saved.tapeB v) (Fin.last k)=_
    rw [sGuide v (Fin.last k),atWall]
    exact wallChart v (by rwa [atWall] at loV) (by rwa [zB] at hiV)
  have bRun := texActualDetectorParkedBReverse mark z rfl c.headB left bChart ownsA ownsB
    (by change ownsA c.headA; simpa using leaseA 0 mp)
    (fun v loV hiV=>leaseB v (by rwa [atWall] at loV) (by rwa [zB] at hiV))
  have distance : (z.headB-c.headB).toNat+1=2*m+1 := by
    rw [zB,atWall]
    change (W+((8*m:Nat):Int)-(W+((6*m:Nat):Int))).toNat+1=2*m+1
    omega
  rw [distance] at bRun
  let out : Configuration 2 _ _:=⟨1,saved.tapeA,saved.tapeB,c.headA,c.headB⟩
  have measuredB:TexOriginalMeasuredWriteBank bHome z (2*m+1) out ownsA ownsB:=
    ⟨bRun.1,bRun.2.1,bRun.2.2⟩
  have full:=texOriginalMeasuredWriteBankAppend firstHome bHome (phaseSpliceOldCfg 2 seed10) (phaseSpliceNewCfg 10 aOut) (0:Fin 2) out
    (3*m+2+m) (2*m+1) (Nat.succ_pos _) ownsA ownsB joinedA measuredB
  have pose:y=phaseSpliceNewCfg 12 out:=full.atStop
  have modeJoin : (phaseSpliceNewCfg 10 aOut).state=(11:Fin 12) := rfl
  rw [modeJoin,←pose] at full
  refine ⟨full,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pose]
    rfl
  · rw [pose]
    rfl
  · rw [pose]
    rfl
  · rw [pose]; exact sTape
  · rw [pose]; exact sLeft
  · intro i hi; rw [pose]; exact sData i hi
  · intro j hj z; rw [pose]; exact sOther j hj z
  · intro z j; rw [pose]; exact sGuide z j
  · intro z ne; rw [pose]; exact sLeftOutside z ne
  · intro z away; rw [pose]; exact sOff _ le_rfl z away
  · intro z; rw [pose]; exact sRaw z

end TwoTapes.Physical.Preparation
