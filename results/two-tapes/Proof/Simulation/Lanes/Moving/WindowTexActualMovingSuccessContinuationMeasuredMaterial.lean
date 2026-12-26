module
public import WindowTexActualMovingSuccessContinuationTableMaterial
public import WindowTexActualMovingFreshNextReadyMaterial
public import WindowTexActualMovingSuccessAdvanceMeasuredMaterial
public import WindowTexActualMovingSuccessTransferFieldsMaterial
public import WindowTexActualMovingSuccessFinishFromMeasuredAdvanceMaterial
public import WindowTexOriginalActualMovingAdvanceAfterShift
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Genuine successful continuation49 after all lanes shifted.
Physically author the W-high cue, retire the saved-left cue and mark
the emitted slot even if empty, advance the actual original counter,
seek the real next allocated slot, author its new short/cap, and
return to W-high while erasing precisely the temporary cue. -/
theorem texActualMovingSuccessContinuationMeasuredMaterial {q p a b raw r k g:Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (F:TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (loB hiB guide:Fin (TexEpochRecordGuideSize r*b)→Bool)
    (D:(Fin (k+1)→Bool)≃Fin r) (hg:0<r) (lane:Fin k) (E:Fin p≃TexOriginalLogicalRecord k g)
    (readGuide:Fin raw→Bool) (loRead hiRead:Fin raw→Bool) (outerRead:Fin raw→Fin (TexEpochRecordGuideSize r))
    (_guideOld:∀ w,guide w=readGuide (F.oldWord w))
    (loOld:∀ w,loB w=loRead (F.oldWord w)) (hiOld:∀ w,hiB w=hiRead (F.oldWord w))
    (outerOld:∀ w,stationarySlotPayload (texEpochRecordGuidePos hg) w=outerRead (F.oldWord w))
    (guideRaw:∀x y,stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y→guide x=guide y)
    (c:Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b)) (entry:c.state=0)
    (A1 W Bc ALo B0:Int) (m n u j K:Nat) (mp:0<m) (np:10≤n) (up:0<u) (fit:u≤2*m) (Kp:8≤K)
    (more:j+1<2^u) (atA:c.headA=A1+Int.ofNat (j*(K*m))) (atB:c.headB=W+Int.ofNat (6*m))
    (layout:Bc=W+Int.ofNat ((n+2)*m)) (arithHigh:ALo+Int.ofNat (u-1)=Bc-2) (shortHigh:B0+Int.ofNat (m-1)=Bc-2)
    (zeroGuide:∀ z,W+Int.ofNat (6*m)≤z→z≤Bc-2 →texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=false)
    (savedLeft:∀ i≤m+1,texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat i))=decide (i=m+1))
    (rightChart:∀ z,W+Int.ofNat (6*m)≤z→z≤Bc-1 →guide (c.tapeB z)=decide (z=Bc-1))
    (arithChart:∀ i<u,let w:=c.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u))
    (shortChart:∀ i<m,let w:=c.tapeB (B0+Int.ofNat i);loB w=decide (i=0)∧hiB w=decide (i+1=m))
    (index:texSlotCounterValue u (fun i=>F.digit (c.tapeB (ALo+Int.ofNat i)))=j)
    (putFirst putLater:Fin (TexActualSuccessShiftA p a)→Bool→Bool→Fin (TexActualSuccessShiftA p a))
    (allocatedSeed:Configuration 6 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (allocated:Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (origin:allocatedSeed.headA=A1) (guides:TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed (2^u) allocated)
    (readFirst:∀ y l h,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (putFirst y l h)))=l)
    (readLater:∀ y l h,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (putLater y l h)))=l)
    (guideHeld:∀ z,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA z)))=
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (allocated.tapeA z))))
    (ownsA ownsB writesA writesB counterWrite:Int→Prop)
    (wholeLease:∀ i<2^u,∀ t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (currentFlag:writesA c.headA) (nextLease:∀ i≤4*m,ownsA (A1+Int.ofNat ((j+1)*(K*m))+Int.ofNat i)∧writesA (A1+Int.ofNat ((j+1)*(K*m))+Int.ofNat i))
    (corridor:∀ z,W+Int.ofNat (6*m)≤z→z≤Bc-1 → ownsB z)
    (arith:∀ i<u,ownsB (ALo+Int.ofNat i)∧counterWrite (ALo+Int.ofNat i))
    (shortLease:∀ i<m,ownsB (B0+Int.ofNat i))
    (cueGrant:writesB (W+Int.ofNat (6*m))) (savedGrant:writesB (W+Int.ofNat (7*m+1))) :
    let low:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let cue:=texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane true
    let flag:=texOriginalActualRetireSavedAndFlagTable (a:=TexSelectedAllocatorFullA p a) hg true
    let advance:=texOriginalActualMovingAdvanceAfterShiftTable F guide low
    let _ready:=texActualMovingFreshNextReadyTableMaterial hN hw ha hA hp F loB hiB D hg lane
    let first:=phaseSpliceTable cue flag (1:Fin 2) (0:Fin 6)
    let _second:=phaseSpliceTable first advance (7:Fin 8) (0:Fin 15)
    let T:=texActualMovingSuccessContinuationTableMaterial hN hw ha hA hp F loB hiB guide D hg lane
    let S:=W+Int.ofNat (7*m+1)
    let fPaid:=m+4
    let aPaid:=((Bc-1)-S).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u+(1+K*m)
    let rPaid:=(u+(m+(m+m))+u)+u+(4*m+2+4*m+1)+(((Bc-2)-(W+Int.ofNat (6*m))).toNat+1+1)
    let paid:=1+fPaid+aPaid+rPaid
    let seed:=phaseSpliceOldCfg 26 (phaseSpliceOldCfg 15 (phaseSpliceOldCfg 6 c))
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
    paid≤(2*n+K+28)*m := by
  intro low cue flag advance ready first second T S fPaid aPaid rPaid paid seed y
  let prefixSeed:=phaseSpliceOldCfg 15 (phaseSpliceOldCfg 6 c)
  let prefixPaid:=1+fPaid+aPaid
  let mid:Configuration 23 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b):=run second prefixSeed prefixPaid
  have prefixReceipt :
    TexOriginalMeasuredWriteBank second prefixSeed prefixPaid mid ownsA ownsB ∧ mid.state=22 ∧
    mid.headA=A1+Int.ofNat ((j+1)*(K*m)) ∧ mid.headB=ALo ∧
    texSlotCounterValue u (fun i=>F.digit (mid.tapeB (ALo+Int.ofNat i)))=j+1 ∧
    stationarySlotPayload (by decide : 0<2) (mid.tapeA c.headA)=(0:Fin 2) ∧
    texEpochRecordLeftRead hg (mid.tapeB S)=false ∧
    (∀ v,stationarySlotOld (by decide : 0<2) (mid.tapeA v)=stationarySlotOld (by decide : 0<2) (c.tapeA v)) ∧
    (∀ v,v≠c.headA → mid.tapeA v=c.tapeA v) ∧
    (∀ v,v≠c.headB → v≠S → (∀ i<u,v≠ALo+Int.ofNat i) → mid.tapeB v=c.tapeB v) ∧
    (∀ i<u,let v:=mid.tapeB (ALo+Int.ofNat i);F.lo v=decide (i=0)∧F.hi v=decide (i+1=u)) ∧
    (∀ i<m,let v:=mid.tapeB (B0+Int.ofNat i);loB v=decide (i=0)∧hiB v=decide (i+1=m)) ∧
    (∀ i≤4*m,low (mid.tapeA (mid.headA+Int.ofNat i))=decide (i=0)) ∧
    (∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-2 → texEpochLaneGuideRead D hg (mid.tapeB v) lane.castSucc=decide (v=W+Int.ofNat (6*m))) ∧
    prefixPaid≤(n+K+12)*m :=
    texActualMovingSuccessAdvanceMeasuredMaterial hN hw ha hA hp F loB hiB guide D hg lane loRead hiRead outerRead loOld hiOld outerOld guideRaw
      c entry A1 W Bc ALo B0 m n u j K mp np up fit Kp more atA atB layout arithHigh shortHigh zeroGuide savedLeft rightChart
      arithChart shortChart index putFirst putLater allocatedSeed allocated origin guides readFirst readLater guideHeld
      ownsA ownsB writesA writesB counterWrite wholeLease currentFlag corridor arith cueGrant savedGrant
  obtain ⟨measured,midMode,midA,midB,midValue,midFlag,midClear,midOld,midOff,midOutside,midArith,midShort,midSlot,midCue,midBound⟩:=prefixReceipt
  exact texActualMovingSuccessFinishFromMeasuredAdvanceMaterial hN hw ha hA hp F loB hiB D hg lane E c
    second prefixSeed mid prefixPaid A1 W Bc ALo B0 m n u j K mp np up fit Kp atA atB layout arithHigh shortHigh
    midMode midA midB midValue midFlag midClear midOld midOff midOutside midArith midShort midSlot midCue midBound
    ownsA ownsB writesA writesB measured nextLease (fun i hi=>(arith i hi).1) shortLease (fun v lo hi=>corridor v lo (by omega)) cueGrant

end TwoTapes.Physical.Preparation
