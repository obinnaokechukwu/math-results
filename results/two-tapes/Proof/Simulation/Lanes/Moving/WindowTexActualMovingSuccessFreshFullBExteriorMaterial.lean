module
public import WindowTexActualMovingSuccessTransferFieldsMaterial
public import WindowTexActualMovingFreshNextReadyMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Additional literal W and allocator navigation field custody
through the actual fresh26 successor of the measured first23 run.
Uses existing native fresh physical raw/guide/left observers. -/
theorem texActualMovingSuccessFreshFullBExteriorMaterial {p a b raw r k g : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (F : TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (loB hiB : Fin (TexEpochRecordGuideSize r*b)→Bool)
    (D : (Fin (k+1)→Bool)≃Fin r) (hg:0<r) (lane:Fin k) (E:Fin p≃TexOriginalLogicalRecord k g)
    (second:Table 23 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (prefixSeed mid:Configuration 23 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (prefixPaid:Nat)
    (A1 W Bc ALo B0:Int) (m n u j K:Nat) (mp:0<m) (np:10≤n) (up:0<u) (fit:u≤2*m)

    (layout:Bc=W+Int.ofNat ((n+2)*m)) (arithHigh:ALo+Int.ofNat (u-1)=Bc-2) (shortHigh:B0+Int.ofNat (m-1)=Bc-2)
    (midMode:mid.state=22) (midA:mid.headA=A1+Int.ofNat ((j+1)*(K*m))) (midB:mid.headB=ALo)
    (midArith:∀ i<u,let v:=mid.tapeB (ALo+Int.ofNat i);F.lo v=decide (i=0)∧F.hi v=decide (i+1=u))
    (midShort:∀ i<m,let v:=mid.tapeB (B0+Int.ofNat i);loB v=decide (i=0)∧hiB v=decide (i+1=m))
    (midSlot:∀ i≤4*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (mid.tapeA (mid.headA+Int.ofNat i))))=decide (i=0))
    (midCue:∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-2 → texEpochLaneGuideRead D hg (mid.tapeB v) lane.castSucc=decide (v=W+Int.ofNat (6*m)))
    (ownsA ownsB writesA writesB:Int→Prop)
    (measured:TexOriginalMeasuredWriteBank second prefixSeed prefixPaid mid ownsA ownsB)
    (nextLease:∀ i≤4*m,ownsA (A1+Int.ofNat ((j+1)*(K*m))+Int.ofNat i)∧writesA (A1+Int.ofNat ((j+1)*(K*m))+Int.ofNat i))
    (arithLease:∀ i<u,ownsB (ALo+Int.ofNat i)) (shortLease:∀ i<m,ownsB (B0+Int.ofNat i))
    (corridor:∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → ownsB z)
    (cueGrant:writesB (W+Int.ofNat (6*m))) :
    let ready:=texActualMovingFreshNextReadyTableMaterial hN hw ha hA hp F loB hiB D hg lane
    let T:=phaseSpliceTable second ready (22:Fin 23) (0:Fin 26)
    let rPaid:=(u+(m+(m+m))+u)+u+(4*m+2+4*m+1)+(((Bc-2)-(W+Int.ofNat (6*m))).toNat+1+1)
    let paid:=prefixPaid+rPaid
    let seed:=phaseSpliceOldCfg 26 prefixSeed
    let y:=run T seed paid
    ∀ z,z≠W+Int.ofNat (6*m)→y.tapeB z=mid.tapeB z := by
  intro ready T rPaid paid seed y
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
  obtain ⟨rRun,rm,rA,rB,rShort,rCap,rNav,rData,rOff,rZero,rOutside,rOther,rLeft,rRaw,rBound⟩:=freshReceipt
  have rRunActual:TexOriginalMeasuredWriteBank ready (phaseSpliceView (0:Fin 26) mid) rPaid rOut ownsA ownsB:=rRun
  have midStop:mid.state=22:=midMode
  have full:=texOriginalMeasuredWriteBankAppend second ready prefixSeed
    mid (0:Fin 26) rOut prefixPaid rPaid (by dsimp [rPaid]; omega) ownsA ownsB measured rRunActual
  rw [midStop] at full
  have pose:y=phaseSpliceNewCfg 23 rOut:=full.atStop
  intro z ne
  rw [pose]
  exact rOutside z ne

end TwoTapes.Physical.Preparation
