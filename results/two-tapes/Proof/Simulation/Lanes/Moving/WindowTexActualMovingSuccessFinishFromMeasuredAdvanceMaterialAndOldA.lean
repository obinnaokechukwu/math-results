module
public import WindowTexActualMovingSuccessTransferFieldsMaterial
public import WindowTexActualMovingFreshNextReadyMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Mount the real fresh26 suffix on a measured first23 terminal.
All initial/prefix data are explicit physical field facts, while
the suffix is produced by its existing native positive paid run.
This abstraction is used only with the actual first23 theorem. -/
theorem texActualMovingSuccessFinishFromMeasuredAdvanceMaterialAndOldA {p a b raw r k g : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (F : TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (loB hiB : Fin (TexEpochRecordGuideSize r*b)→Bool)
    (D : (Fin (k+1)→Bool)≃Fin r) (hg:0<r) (lane:Fin k) (E:Fin p≃TexOriginalLogicalRecord k g)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (second:Table 23 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (prefixSeed mid:Configuration 23 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (prefixPaid:Nat)
    (A1 W Bc ALo B0:Int) (m n u j K:Nat) (mp:0<m) (np:10≤n) (up:0<u) (fit:u≤2*m) (Kp:8≤K)
    (atA:c.headA=A1+Int.ofNat (j*(K*m))) (atB:c.headB=W+Int.ofNat (6*m))
    (layout:Bc=W+Int.ofNat ((n+2)*m)) (arithHigh:ALo+Int.ofNat (u-1)=Bc-2) (shortHigh:B0+Int.ofNat (m-1)=Bc-2)
    (midMode:mid.state=22) (midA:mid.headA=A1+Int.ofNat ((j+1)*(K*m))) (midB:mid.headB=ALo)
    (midValue:texSlotCounterValue u (fun i=>F.digit (mid.tapeB (ALo+Int.ofNat i)))=j+1)
    (midFlag:stationarySlotPayload (by decide : 0<2) (mid.tapeA c.headA)=(0:Fin 2))
    (midClear:texEpochRecordLeftRead hg (mid.tapeB (W+Int.ofNat (7*m+1)))=false)
    (midOld:∀ v,stationarySlotOld (by decide : 0<2) (mid.tapeA v)=stationarySlotOld (by decide : 0<2) (c.tapeA v))
    (midOff:∀ v,v≠c.headA → mid.tapeA v=c.tapeA v)
    (midOutside:∀ v,v≠c.headB → v≠W+Int.ofNat (7*m+1) → (∀ i<u,v≠ALo+Int.ofNat i) → mid.tapeB v=c.tapeB v)
    (midArith:∀ i<u,let v:=mid.tapeB (ALo+Int.ofNat i);F.lo v=decide (i=0)∧F.hi v=decide (i+1=u))
    (midShort:∀ i<m,let v:=mid.tapeB (B0+Int.ofNat i);loB v=decide (i=0)∧hiB v=decide (i+1=m))
    (midSlot:∀ i≤4*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (mid.tapeA (mid.headA+Int.ofNat i))))=decide (i=0))
    (midCue:∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-2 → texEpochLaneGuideRead D hg (mid.tapeB v) lane.castSucc=decide (v=W+Int.ofNat (6*m)))
    (midBound:prefixPaid≤(n+K+12)*m)
    (ownsA ownsB writesA writesB:Int→Prop)
    (measured:TexOriginalMeasuredWriteBank second prefixSeed prefixPaid mid ownsA ownsB)
    (nextLease:∀ i≤4*m,ownsA (A1+Int.ofNat ((j+1)*(K*m))+Int.ofNat i)∧writesA (A1+Int.ofNat ((j+1)*(K*m))+Int.ofNat i))
    (arithLease:∀ i<u,ownsB (ALo+Int.ofNat i)) (shortLease:∀ i<m,ownsB (B0+Int.ofNat i))
    (corridor:∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → ownsB z)
    (cueGrant:writesB (W+Int.ofNat (6*m))) :
    let ready:=texActualMovingFreshNextReadyTableMaterial hN hw ha hA hp F loB hiB D hg lane
    let T:=phaseSpliceTable second ready (22:Fin 23) (0:Fin 26)
    let S:=W+Int.ofNat (7*m+1)
    let rPaid:=(u+(m+(m+m))+u)+u+(4*m+2+4*m+1)+(((Bc-2)-(W+Int.ofNat (6*m))).toNat+1+1)
    let paid:=prefixPaid+rPaid
    let seed:=phaseSpliceOldCfg 26 prefixSeed
    let y:=run T seed paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB∧y.state=48∧
    y.headA=A1+Int.ofNat ((j+1)*(K*m))∧y.headB=W+Int.ofNat (6*m)∧
    texSlotCounterValue u (fun i=>F.digit (y.tapeB (ALo+Int.ofNat i)))=j+1∧
    stationarySlotPayload (by decide : 0<2) (y.tapeA c.headA)=(0:Fin 2)∧
    texEpochRecordLeftRead hg (y.tapeB S)=false∧
    (∀ z,∀ l,texEpochIncomingSlotDatum hp E (y.tapeA z) l=texEpochIncomingSlotDatum hp E (c.tapeA z) l)∧
    (∀ z,z≠c.headA→(∀ i≤4*m,z≠A1+Int.ofNat ((j+1)*(K*m))+Int.ofNat i)→y.tapeA z=c.tapeA z)∧
    (∀ i<m,let w:=y.tapeA (y.headA+Int.ofNat i);rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m))∧
    (∀ i≤4*m,texEpochSlotOneWindowCap (y.tapeA (y.headA+Int.ofNat i))=decide (i=4*m))∧
    (∀ z,W+Int.ofNat (6*m)≤z→z≤Bc-2 →texEpochLaneGuideRead D hg (y.tapeB z) lane.castSucc=false)∧
    (∀ z,z≠W+Int.ofNat (6*m)→z≠S→(∀ i<u,z≠ALo+Int.ofNat i)→y.tapeB z=c.tapeB z)∧
    paid≤(2*n+K+28)*m ∧
    (∀ z,(∀ i≤4*m,z≠A1+Int.ofNat ((j+1)*(K*m))+Int.ofNat i) →
      stationarySlotOld (by decide:0<2) (y.tapeA z)=stationarySlotOld (by decide:0<2) (c.tapeA z)) := by
  intro ready T S rPaid paid seed y
  let w:Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b):=phaseSpliceView (0:Fin 2) mid
  let low:=fun v=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp v))
  have wA:w.headA=A1+Int.ofNat ((j+1)*(K*m)):=midA
  have wB:w.headB=ALo:=midB
  have wArith:∀ i<u,let v:=w.tapeB (ALo+Int.ofNat i);F.lo v=decide (i=0)∧F.hi v=decide (i+1=u):=midArith
  have wShort:∀ i<m,let v:=w.tapeB (B0+Int.ofNat i);loB v=decide (i=0)∧hiB v=decide (i+1=m):=midShort
  have wSlot:∀ i≤4*m,low (w.tapeA (w.headA+Int.ofNat i))=decide (i=0):=midSlot
  have wCue:∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-2 → texEpochLaneGuideRead D hg (w.tapeB v) lane.castSucc=decide (v=W+Int.ofNat (6*m)):=midCue
  let freshSeed:Configuration 26 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b):=phaseSpliceView (0:Fin 26) mid
  let rOut:Configuration 26 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b):=run ready freshSeed rPaid
  have freshReceipt :
    TexOriginalMeasuredWriteBank ready freshSeed rPaid rOut ownsA ownsB ∧ rOut.state=25 ∧
    rOut.headA=w.headA ∧ rOut.headB=W+Int.ofNat (6*m) ∧
    (∀ i<m,let word:=rOut.tapeA (w.headA+Int.ofNat i); rulerLowBit (texActualDetectorFixedShortRead hp ha hA word)=decide (i=0)∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA word)=decide (i+1=m)) ∧
    (∀ i≤4*m,texEpochSlotOneWindowCap (rOut.tapeA (w.headA+Int.ofNat i))=decide (i=4*m)) ∧
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (rOut.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (w.tapeA z)) ∧
    (∀ z,∀ j,texEpochIncomingSlotDatum hp E (rOut.tapeA z) j=texEpochIncomingSlotDatum hp E (w.tapeA z) j) ∧
    (∀ z,(∀ i≤4*m,z≠w.headA+Int.ofNat i) → rOut.tapeA z=w.tapeA z) ∧
    (∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (rOut.tapeB z) lane.castSucc=false) ∧
    (∀ z,z≠W+Int.ofNat (6*m) → rOut.tapeB z=w.tapeB z) ∧
    (∀ z,∀ j,j≠lane.castSucc → texEpochLaneGuideRead D hg (rOut.tapeB z) j=texEpochLaneGuideRead D hg (w.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (rOut.tapeB z)=texEpochRecordLeftRead hg (w.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (rOut.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (w.tapeB z)) ∧
    rPaid≤(n+16)*m :=
    texActualMovingFreshNextReadyMaterial hN hw ha hA hp F loB hiB D hg lane E w rfl ALo B0 Bc W u m n up mp fit np
      wB arithHigh shortHigh layout wArith wShort wSlot wCue ownsA ownsB writesA writesB
      (by rw [wA]; exact nextLease) arithLease shortLease corridor cueGrant
  obtain ⟨rRun,rm,rA,rB,rShort,rCap,_rNav,rData,rOff,rZero,rOutside,_rOther,_rLeft,_rRaw,rBound⟩:=freshReceipt
  have rRunActual:TexOriginalMeasuredWriteBank ready (phaseSpliceView (0:Fin 26) mid) rPaid rOut ownsA ownsB:=rRun
  have midStop:mid.state=22:=midMode
  have full:=texOriginalMeasuredWriteBankAppend second ready prefixSeed
    mid (0:Fin 26) rOut prefixPaid rPaid (by dsimp [rPaid]; omega) ownsA ownsB measured rRunActual
  rw [midStop] at full
  have pose:y=phaseSpliceNewCfg 23 rOut:=full.atStop
  let out:=phaseSpliceNewCfg 23 rOut
  have outMode:out.state=48:=congrArg (phaseSpliceNewMode 23) rm
  have outA:out.headA=w.headA:=rA
  have outB:out.headB=W+Int.ofNat (6*m):=rB
  have val:texSlotCounterValue u (fun i=>F.digit (w.tapeB (ALo+Int.ofNat i)))=j+1:=midValue
  have flagHeld:stationarySlotPayload (by decide : 0<2) (w.tapeA c.headA)=(0:Fin 2):=midFlag
  have clearHeld:texEpochRecordLeftRead hg (w.tapeB S)=false:=midClear
  have midCost:prefixPaid≤(n+K+12)*m:=midBound
  have endCost:rPaid≤(n+16)*m:=rBound
  have fields:=texActualMovingSuccessTransferFieldsMaterial ha hA hp F D hg lane E c w out A1 W Bc ALo m n u j K mp np fit Kp
    atA atB layout arithHigh wA outA outB val flagHeld clearHeld midOld midOff midOutside
    rData rOff rOutside rShort rCap rZero (prefixPaid) rPaid midCost endCost
  rw [pose]
  obtain ⟨poseA,poseB,value,currentFlag,savedCleared,datum,exterior,short,cap,zeroCue,bOutside,bill⟩:=fields
  refine ⟨full,outMode,poseA,poseB,value,currentFlag,savedCleared,datum,exterior,short,cap,zeroCue,bOutside,bill,?_⟩
  intro z off
  have held:rOut.tapeA z=w.tapeA z:=rOff z (by rw [wA]; exact off)
  change stationarySlotOld (by decide:0<2) (rOut.tapeA z)=stationarySlotOld (by decide:0<2) (c.tapeA z)
  rw [held]
  exact midOld z

end TwoTapes.Physical.Preparation
