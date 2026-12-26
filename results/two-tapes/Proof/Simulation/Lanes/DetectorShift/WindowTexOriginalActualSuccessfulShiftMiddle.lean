module
public import WindowTexOriginalActualSuccessfulShiftLaneTable
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual active stage author and return to the physically
stamped retained cue. Only the current slot's independent
caps and the selected temporary cue change. No stale cap from
a returned child is used. -/
theorem texOriginalActualSuccessfulShiftMiddle {p a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (slotLow shortHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (highB lowB : Fin (TexEpochRecordGuideSize r*b)→Bool)
    (lowFactor : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y→slotLow x=slotLow y)
    (highFactor : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y→shortHigh x=shortHigh y)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (Aj W Bc : Int) (m K n used : Nat) (mp : 0<m) (Kp : 8≤K) (np : 0<n) (fit : used≤m)
    (atNear : c.headA=Aj+Int.ofNat m) (atHigh : c.headB=Bc-2)
    (layout : Bc=W+Int.ofNat ((n+2)*m))
    (bChart : ∀ i<m,let y:=c.tapeB (signedRulerAddress c.headB .left i); highB y=decide (i=0) ∧ lowB y=decide (i+1=m))
    (lowChart : ∀ i≤7*m,slotLow (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (shortChart : ∀ i<m,shortHigh (c.tapeA (Aj+Int.ofNat i))=decide (i+1=m))
    (cueChart : ∀ z,W+Int.ofNat used≤z→z≤c.headB→texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=decide (z=W+Int.ofNat used))
    (ownsA ownsB writesA writesB : Int→Prop)
    (wholeLease : ∀ i<K*m,ownsA (Aj+Int.ofNat i))
    (stageGrant : ∀ i≤6*m,writesA (Aj+Int.ofNat (m+i)))
    (leaseB : ∀ i<m,ownsB (signedRulerAddress c.headB .left i))
    (cueLease : ∀ z,W+Int.ofNat used≤z→z≤c.headB→ ownsB z)
    (cueGrant : writesB (W+Int.ofNat used)) :
    let paint:=texEpochSlotOneWindowCapClearPairs (p:=p) (a:=a) highB lowB 5
    let stamp:=texEpochSlotOneFinalWindowCapTable (p:=p) (a:=a) (b:=TexEpochRecordGuideSize r*b)
    let first:=phaseSpliceTable paint stamp (23:Fin 24) (0:Fin 2)
    let seekLow:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*b) slotLow .left .stay false
    let seekHigh:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*b) shortHigh .right .stay false
    let cross:=texActualSuccessShiftLeaveARight (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*b)
    let near:=phaseSpliceTable (phaseSpliceTable seekLow seekHigh (1:Fin 2) (0:Fin 2)) cross (3:Fin 4) (0:Fin 2)
    let author:=phaseSpliceTable (phaseSpliceTable first near (25:Fin 26) (0:Fin 6)) stamp (31:Fin 32) (0:Fin 2)
    let mark:=fun w=>texEpochLaneGuideRead D hg w lane.castSucc
    let ret:=phaseSpliceTable (taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) mark)
      (texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane false) (1:Fin 2) (0:Fin 2)
    let T:=phaseSpliceTable author ret (33:Fin 34) (0:Fin 4)
    let authorSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 (texFixedForwardPairSeed 5 c)))
    let seed:=phaseSpliceOldCfg 4 authorSeed
    let aPaid:=6*(m+m)+1+(7*m+1+m+1)+1
    let d:=(c.headB-(W+Int.ofNat used)).toNat+1
    let paid:=aPaid+(d+1)
    let R:=run T seed
    let y:=R paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=37 ∧
    y.headA=Aj+Int.ofNat m ∧ y.headB=W+Int.ofNat used ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (y.tapeA (Aj+Int.ofNat (m+i)))=decide (i=0∨i=6*m)) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,(∀ i≤6*m,z≠Aj+Int.ofNat (m+i))→y.tapeA z=c.tapeA z) ∧
    (∀ z,W+Int.ofNat used≤z→z≤c.headB→mark (y.tapeB z)=false) ∧
    (∀ z,z≠W+Int.ofNat used→y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,j≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    paid≤(n+26)*m := by
  intro paint stamp first seekLow seekHigh cross near author mark ret T authorSeed seed aPaid d paid R y
  obtain ⟨aEarly,aMode,aA,aB,aRawB,aCap,aRawA,aOff,aVisit,aBill⟩:=
    texOriginalActualActiveStageAuthorsBothCaps highB lowB slotLow shortHigh lowFactor highFactor c entry Aj m K mp Kp atNear
      bChart lowChart shortChart ownsA ownsB writesA wholeLease stageGrant leaseB
  let au:=run author authorSeed aPaid
  have auMode : au.state=33 := aMode
  have measuredA : TexOriginalMeasuredWriteBank author authorSeed aPaid au ownsA ownsB :=
    ⟨by rw [auMode]; exact aEarly,rfl,aVisit⟩
  let x:=phaseSpliceView (0:Fin 2) au
  have xA:x.headA=Aj+Int.ofNat m:=aA
  have xB:x.headB=c.headB:=aB
  have xRaw:x.tapeB=c.tapeB:=aRawB
  have xChart : ∀ z,W+Int.ofNat used≤z→z≤x.headB→mark (x.tapeB z)=decide (z=W+Int.ofNat used) := by
    rw [xRaw,xB]; exact cueChart
  obtain ⟨early,mode,aa,bb,rawA,zero,off,other,left,raw,visit,bill⟩:=
    texOriginalActualShiftReturnsToRetainedCue D hg lane x rfl W Bc n m used mp fit np layout (xB.trans atHigh) xChart
      ownsA ownsB writesB (aVisit _ le_rfl).1 (by rw [xB]; exact cueLease) cueGrant
  rw [xB] at early mode aa bb rawA zero off other left raw visit bill
  let out:=run ret (phaseSpliceView (0:Fin 4) au) (d+1)
  have outMode : out.state=3 := mode
  have outRawA : out.tapeA=x.tapeA := rawA
  have measuredR : TexOriginalMeasuredWriteBank ret (phaseSpliceView (0:Fin 4) au) (d+1) out ownsA ownsB :=
    ⟨by rw [outMode]; exact early,rfl,visit⟩
  have joined:=texOriginalMeasuredWriteBankAppend author ret authorSeed au (0:Fin 4) out aPaid (d+1) (Nat.succ_pos _) ownsA ownsB measuredA measuredR
  rw [auMode] at joined
  have result:y=phaseSpliceNewCfg 34 out:=joined.atStop
  rw [←result] at joined
  refine ⟨joined,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [result]; exact congrArg (phaseSpliceNewMode 34) mode
  · rw [result]; exact aa.trans xA
  · rw [result]; exact bb
  · intro i hi; rw [result]
    change texEpochSlotOneWindowCap (out.tapeA (Aj+Int.ofNat (m+i)))=decide (i=0∨i=6*m)
    rw [outRawA]
    exact aCap i hi
  · intro z; rw [result]
    change stationarySlotOld (by decide : 0<2) (out.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)
    rw [outRawA]
    exact aRawA z
  · intro z no; rw [result]
    change out.tapeA z=c.tapeA z
    rw [outRawA]
    exact aOff z no
  · intro z lo hi; rw [result]; exact zero z lo hi
  · intro z no; rw [result]; exact (off z no).trans (congrFun xRaw z)
  · intro z j hj; rw [result]; exact (other z j hj).trans (congrArg (fun w=>texEpochLaneGuideRead D hg w j) (congrFun xRaw z))
  · intro z; rw [result]; exact (left z).trans (congrArg (texEpochRecordLeftRead hg) (congrFun xRaw z))
  · intro z; rw [result]; exact (raw z).trans (congrArg (stationarySlotOld (texEpochRecordGuidePos hg)) (congrFun xRaw z))
  · dsimp [paid]
    have billA : aPaid=20*m+4 := aBill
    rw [billA,show (n+26)*m=(n+2)*m+24*m from Nat.add_mul (n+2) 24 m]
    omega

end TwoTapes.Physical.Preparation
