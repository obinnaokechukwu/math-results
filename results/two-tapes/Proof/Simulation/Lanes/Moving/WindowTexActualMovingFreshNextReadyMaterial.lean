module
public import WindowTexActualMovingFreshNextReadyTableMaterial
public import WindowTexActualMovingFreshCapFromShortHighMaterial
public import WindowTexActualMovingNextSlotAuthorsShortGuideWithIncomingMaterial
public import WindowTexOriginalActualActiveStageRewindsAndConsumesNear
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual next unused slot from obtained arithmetic-low.
Both genuine rulers and independent 4m endpoint are produced.
A still holds assigned incoming data; B returns to the actual
previously authored W-high cue and erases it. -/
theorem texActualMovingFreshNextReadyMaterial {p a b ar r k g : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (F : TexSlotCounterLens (TexEpochRecordGuideSize r*b) ar)
    (loB hiB : Fin (TexEpochRecordGuideSize r*b) → Bool)
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (lane : Fin k) (E : Fin p≃TexOriginalLogicalRecord k g)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (ALo B0 Bc W : Int) (u m n : Nat) (up : 0<u) (mp : 0<m) (fit : u≤2*m) (np : 10≤n)
    (atB : c.headB=ALo) (arithHigh : ALo+Int.ofNat (u-1)=Bc-2) (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (layout : Bc=W+Int.ofNat ((n+2)*m))
    (arithChart : ∀ i<u,let w:=c.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u))
    (shortChart : ∀ i<m,let w:=c.tapeB (B0+Int.ofNat i); loB w=decide (i=0)∧hiB w=decide (i+1=m))
    (slotChart : ∀ i≤4*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (c.tapeA (c.headA+Int.ofNat i))))=decide (i=0))
    (cueChart : ∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=decide (z=W+Int.ofNat (6*m)))
    (ownsA ownsB writesA writesB : Int → Prop)
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i)∧writesA (c.headA+Int.ofNat i))
    (arithLease : ∀ i<u,ownsB (ALo+Int.ofNat i))
    (shortLease : ∀ i<m,ownsB (B0+Int.ofNat i))
    (cueLease : ∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → ownsB z)
    (grant : writesB (W+Int.ofNat (6*m))) :
    let short:=texActualMovingNextSlotShortGuideTableMaterial hN hw ha hA hp F loB hiB
    let highSeek:=texOriginalSiblingCounterHighSeek (a:=TexActualSuccessShiftA p a) F.hi
    let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let cap:=texActualMovingFreshCapAtShortTableMaterial loB hiB slotLow
    let mark:=fun w=>texEpochLaneGuideRead D hg w lane.castSucc
    let ret:=phaseSpliceTable (taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) mark)
      (texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane false) (1:Fin 2) (0:Fin 2)
    let high:=phaseSpliceTable short highSeek (9:Fin 10) (0:Fin 2)
    let withCap:=phaseSpliceTable high cap (11:Fin 12) (0:Fin 10)
    let T:=phaseSpliceTable withCap ret (21:Fin 22) (0:Fin 4)
    let seed:=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 10 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 c))))
    let d:=u+(m+(m+m))+u
    let e:=((Bc-2)-(W+Int.ofNat (6*m))).toNat+1+1
    let paid:=d+u+(4*m+2+4*m+1)+e
    let R:=run T seed
    let y:=R paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=25 ∧
    y.headA=c.headA ∧ y.headB=W+Int.ofNat (6*m) ∧
    (∀ i<m,let w:=y.tapeA (c.headA+Int.ofNat i); rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m)) ∧
    (∀ i≤4*m,texEpochSlotOneWindowCap (y.tapeA (c.headA+Int.ofNat i))=decide (i=4*m)) ∧
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (y.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA z)) ∧
    (∀ z,∀ j,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ z,(∀ i≤4*m,z≠c.headA+Int.ofNat i) → y.tapeA z=c.tapeA z) ∧
    (∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → mark (y.tapeB z)=false) ∧
    (∀ z,z≠W+Int.ofNat (6*m) → y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,j≠lane.castSucc → texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    paid≤(n+16)*m := by
  intro short highSeek slotLow cap mark ret high withCap T seed d e paid R y
  obtain ⟨sEarly,sMode,sA,sB,sTape,sVisit,sShort,sNav,sOff,sDatum,sBound⟩:=
    texActualMovingNextSlotAuthorsShortGuideWithIncomingMaterial hN hw ha hA hp E F loB hiB c entry ALo B0 Bc u m up mp fit atB
      arithHigh shortHigh arithChart shortChart ownsA ownsB writesA (fun i hi=>leaseA i (by omega)) arithLease shortLease
  let shortSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 c)
  let st:=run short shortSeed d
  have stMode:st.state=9:=sMode
  have sMeasured:TexOriginalMeasuredWriteBank short shortSeed d st ownsA ownsB:=⟨by rw [stMode]; exact sEarly,rfl,sVisit⟩
  let x:=phaseSpliceView (0:Fin 2) st
  have xB:x.headB=ALo:=sB
  have xA:x.headA=c.headA:=sA
  have xTape:x.tapeB=c.tapeB:=sTape
  have found:=texOriginalLaterDirectCounterLowActuallyReachesShortHigh F x rfl u up (Bc-2)
    (by rw [xB]; exact arithHigh) (fun i hi=>by rw [xTape,xB]; exact (arithChart i hi).2) ownsA ownsB
    (sVisit _ le_rfl).1 (fun i hi=>by rw [xB]; exact arithLease i hi)
  let hOut : Configuration 2 _ _:=⟨1,st.tapeA,c.tapeB,c.headA,Bc-2⟩
  have hMeasured:TexOriginalMeasuredWriteBank highSeek x u hOut ownsA ownsB:=by
    refine ⟨found.1,?_,found.2.2⟩
    rw [found.2.1,xTape,xA] ; rfl
  have joinedH:=texOriginalMeasuredWriteBankAppend short highSeek shortSeed st (0:Fin 2) hOut d u up ownsA ownsB sMeasured hMeasured
  rw [stMode] at joinedH
  let z:=phaseSpliceView (0:Fin 5) (phaseSpliceNewCfg 10 hOut)
  have zSlot(i : Nat)(hi:i≤4*m):slotLow (z.tapeA (z.headA+Int.ofNat i))=decide (i=0):=by
    change rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (st.tapeA (c.headA+Int.ofNat i))))=_
    have h : texActualMovingStageNavReadMaterial hN hw ha hA hp (st.tapeA (c.headA+Int.ofNat i))=
        texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA (c.headA+Int.ofNat i)) := sNav _
    rw [h]
    exact slotChart i hi
  obtain ⟨capMeasured,capMode,capA,capB,capTape,capMark,capOld,capOff⟩:=
    texActualMovingFreshCapFromShortHighMaterial loB hiB slotLow
      (fun u v h=>by unfold slotLow texActualMovingStageNavReadMaterial; rw [h]) z rfl Bc B0 m mp rfl shortHigh shortChart zSlot
      ownsA ownsB writesA leaseA shortLease
  let capSeed:=phaseSpliceView (0:Fin 10) (phaseSpliceNewCfg 10 hOut)
  let cp:=run cap capSeed (4*m+2+4*m+1)
  have capSeedEq:phaseSpliceOldCfg 2 (phaseSpliceOldCfg 3 z)=capSeed:=rfl
  rw [capSeedEq] at capMeasured capMode capA capB capTape capMark capOld capOff
  have joinedC:=texOriginalMeasuredWriteBankAppend high cap (phaseSpliceOldCfg 2 shortSeed) (phaseSpliceNewCfg 10 hOut) (0:Fin 10)
    cp (d+u) (4*m+2+4*m+1) (by omega) ownsA ownsB joinedH capMeasured
  let w:=phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 12 cp)
  have wA:w.headA=c.headA:=capA
  have wB:w.headB=Bc-2:=capB
  have wTape:w.tapeB=c.tapeB:=capTape
  have relative:Bc=W+Int.ofNat (6*m)+Int.ofNat ((n-6+2)*m):=by
    have nat : 6*m+(n-6+2)*m=(n+2)*m := by rw [←Nat.add_mul,show 6+(n-6+2)=n+2 by omega]
    have cast : Int.ofNat (6*m)+Int.ofNat ((n-6+2)*m)=Int.ofNat ((n+2)*m) := by
      rw [show Int.ofNat (6*m)+Int.ofNat ((n-6+2)*m)=Int.ofNat (6*m+(n-6+2)*m) from Int.ofNat_add_ofNat _ _,nat]
    rw [layout,Int.add_assoc,cast]
  obtain ⟨rEarly,rMode,rA,rB,rTape,rZero,rOff,rOther,rLeft,rRaw,rVisit,rCap⟩:=
    texOriginalActualShiftReturnsToRetainedCue D hg lane w rfl (W+Int.ofNat (6*m)) Bc (n-6) m 0 mp (Nat.zero_le _) (by omega) relative wB
      (by simp only [show Int.ofNat 0=0 from rfl,Int.add_zero,wB,wTape]; exact cueChart) ownsA ownsB writesB
      (capMeasured.visits _ le_rfl).1 (by simp only [show Int.ofNat 0=0 from rfl,Int.add_zero,wB]; exact cueLease) (by simpa using grant)
  rw [wB,show Int.ofNat 0=0 from rfl,Int.add_zero] at rEarly rMode rA rB rTape rZero rOff rOther rLeft rRaw rVisit rCap
  let rt:=run ret (phaseSpliceView (0:Fin 4) (phaseSpliceNewCfg 12 cp)) e
  have rtMode : rt.state=3 := rMode
  have rMeasured:TexOriginalMeasuredWriteBank ret (phaseSpliceView (0:Fin 4) (phaseSpliceNewCfg 12 cp)) e rt ownsA ownsB:=
    ⟨by rw [rtMode]; exact rEarly,rfl,rVisit⟩
  have joined:=texOriginalMeasuredWriteBankAppend withCap ret (phaseSpliceOldCfg 10 (phaseSpliceOldCfg 2 shortSeed))
    (phaseSpliceNewCfg 12 cp) (0:Fin 4) rt (d+u+(4*m+2+4*m+1)) e (by dsimp [e]; omega) ownsA ownsB joinedC rMeasured
  rw [show (phaseSpliceNewCfg 12 cp).state=21 from congrArg (phaseSpliceNewMode 12) capMode] at joined
  have result:y=phaseSpliceNewCfg 22 rt:=joined.atStop
  have finalA : y.tapeA=cp.tapeA := by rw [result]; exact rTape
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [result]
    exact joined
  · rw [result]; exact congrArg (phaseSpliceNewMode 22) rMode
  · rw [result]; exact rA.trans wA
  · rw [result]; exact rB
  · intro i hi; rw [finalA]
    have held : stationarySlotOld (by decide : 0<2) (cp.tapeA (c.headA+Int.ofNat i))=stationarySlotOld (by decide : 0<2) (st.tapeA (c.headA+Int.ofNat i)) := capOld _
    dsimp only
    unfold texActualDetectorFixedShortRead
    rw [held]
    exact sShort i hi
  · intro i hi; rw [finalA]; exact capMark i hi
  · intro v; rw [finalA]
    have held : stationarySlotOld (by decide : 0<2) (cp.tapeA v)=stationarySlotOld (by decide : 0<2) (st.tapeA v) := capOld v
    unfold texActualMovingStageNavReadMaterial
    rw [held]
    exact sNav v
  · intro v j; rw [finalA]
    exact (texOriginalActualStageDatumFromOldA hp E j _ _ (capOld v)).trans (sDatum v j)
  · intro v away; rw [finalA]
    have holdCap:cp.tapeA v=st.tapeA v:=by by_contra ne; obtain ⟨i,hi,eq⟩:=capOff v ne; exact away i hi eq
    rw [holdCap]; exact sOff v (fun i hi=>away i (by omega))
  · intro v lo hi; rw [result]; exact rZero v lo hi
  · intro v away; rw [result]; exact (rOff v away).trans (congrFun wTape v)
  · intro v j hj; rw [result]; exact (rOther v j hj).trans (congrArg (fun t=>texEpochLaneGuideRead D hg t j) (congrFun wTape v))
  · intro v; rw [result]; exact (rLeft v).trans (congrArg (texEpochRecordLeftRead hg) (congrFun wTape v))
  · intro v; rw [result]; exact (rRaw v).trans (congrArg (stationarySlotOld (texEpochRecordGuidePos hg)) (congrFun wTape v))
  · dsimp [paid]
    have cap:(n-6+2)*m=(n-4)*m:=by congr 1; omega
    rw [cap] at rCap
    rw [show (n+16)*m=(n-4)*m+20*m by rw [←Nat.add_mul]; congr 1; omega]
    omega

end TwoTapes.Physical.Preparation
