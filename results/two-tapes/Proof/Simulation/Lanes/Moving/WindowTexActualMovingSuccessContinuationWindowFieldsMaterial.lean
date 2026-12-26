module
public import WindowTexActualMovingSuccessTransferFieldsMaterial
public import WindowTexActualMovingFreshNextReadyMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega
public import WindowTexActualMovingSuccessContinuationTableMaterial
public import WindowTexActualMovingSuccessAdvanceMeasuredMaterial
public import WindowTexActualMovingSuccessFinishFromMeasuredAdvanceMaterial
public import WindowTexActualMovingSuccessAdvanceWindowFieldsMaterial
public import WindowTexOriginalActualMovingAdvanceAfterShift

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Additional literal W and allocator navigation field custody
through the actual fresh26 successor of the measured first23 run.
Uses existing native fresh physical raw/guide/left observers. -/
theorem texActualMovingSuccessFinishWindowFieldsMaterial {p a b raw r k g : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (F : TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (loB hiB : Fin (TexEpochRecordGuideSize r*b)→Bool)
    (D : (Fin (k+1)→Bool)≃Fin r) (hg:0<r) (lane:Fin k) (E:Fin p≃TexOriginalLogicalRecord k g)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (second:Table 23 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (prefixSeed mid:Configuration 23 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (prefixPaid:Nat)
    (A1 W Bc ALo B0:Int) (m n u j K:Nat) (mp:0<m) (np:10≤n) (up:0<u) (fit:u≤2*m)

    (layout:Bc=W+Int.ofNat ((n+2)*m)) (arithHigh:ALo+Int.ofNat (u-1)=Bc-2) (shortHigh:B0+Int.ofNat (m-1)=Bc-2)
    (midMode:mid.state=22) (midA:mid.headA=A1+Int.ofNat ((j+1)*(K*m))) (midB:mid.headB=ALo)
    (midOld:∀ v,stationarySlotOld (by decide : 0<2) (mid.tapeA v)=stationarySlotOld (by decide : 0<2) (c.tapeA v))
    (midArith:∀ i<u,let v:=mid.tapeB (ALo+Int.ofNat i);F.lo v=decide (i=0)∧F.hi v=decide (i+1=u))
    (midShort:∀ i<m,let v:=mid.tapeB (B0+Int.ofNat i);loB v=decide (i=0)∧hiB v=decide (i+1=m))
    (midSlot:∀ i≤4*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (mid.tapeA (mid.headA+Int.ofNat i))))=decide (i=0))
    (midCue:∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-2 → texEpochLaneGuideRead D hg (mid.tapeB v) lane.castSucc=decide (v=W+Int.ofNat (6*m)))
    (midRaw:∀ v,v<ALo→stationarySlotOld (texEpochRecordGuidePos hg) (mid.tapeB v)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB v))
    (midOther:∀ v,v<ALo→∀ l,l≠lane.castSucc→texEpochLaneGuideRead D hg (mid.tapeB v) l=texEpochLaneGuideRead D hg (c.tapeB v) l)
    (midLeft:∀ v,v<ALo→v≠W+Int.ofNat (7*m+1)→texEpochRecordLeftRead hg (mid.tapeB v)=texEpochRecordLeftRead hg (c.tapeB v))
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
    (∀ v,v<ALo→stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB v)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB v)) ∧
    (∀ v,v<ALo→∀ l,l≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB v) l=texEpochLaneGuideRead D hg (c.tapeB v) l) ∧
    (∀ v,v<ALo→v≠S→texEpochRecordLeftRead hg (y.tapeB v)=texEpochRecordLeftRead hg (c.tapeB v)) ∧
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (y.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (mid.tapeB z)) := by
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
  obtain ⟨rRun,rm,rA,rB,rShort,rCap,rNav,rData,rOff,rZero,rOutside,rOther,rLeft,rRaw,rBound⟩:=freshReceipt
  have rRunActual:TexOriginalMeasuredWriteBank ready (phaseSpliceView (0:Fin 26) mid) rPaid rOut ownsA ownsB:=rRun
  have midStop:mid.state=22:=midMode
  have full:=texOriginalMeasuredWriteBankAppend second ready prefixSeed
    mid (0:Fin 26) rOut prefixPaid rPaid (by dsimp [rPaid]; omega) ownsA ownsB measured rRunActual
  rw [midStop] at full
  have pose:y=phaseSpliceNewCfg 23 rOut:=full.atStop
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v lo
    rw [pose]
    exact (rRaw v).trans (midRaw v lo)
  · intro v lo l ne
    rw [pose]
    exact (rOther v l ne).trans (midOther v lo l ne)
  · intro v lo ne
    rw [pose]
    exact (rLeft v).trans (midLeft v lo ne)
  · intro z
    rw [pose]
    have same:texActualMovingStageNavReadMaterial hN hw ha hA hp (w.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA z):=
      congrArg (texSelectedAllocatorNavRead hN hw ha hA hp) (midOld z)
    exact (rNav z).trans same
  · intro z
    rw [pose]
    exact rRaw z

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Additional actual W chart and whole allocator-navigation
custody through the successful original 49-state continuation.
Both phases are the same measured first23 and fresh26 runs. -/
theorem texActualMovingSuccessContinuationWindowFieldsMaterial {q p a b raw r k g:Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (F:TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (loB hiB guide:Fin (TexEpochRecordGuideSize r*b)→Bool)
    (D:(Fin (k+1)→Bool)≃Fin r) (hg:0<r) (lane:Fin k) (E:Fin p≃TexOriginalLogicalRecord k g)
    (loRead hiRead:Fin raw→Bool) (outerRead:Fin raw→Fin (TexEpochRecordGuideSize r))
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
    (∀ v,v<ALo→stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB v)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB v)) ∧
    (∀ v,v<ALo→∀ l,l≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB v) l=texEpochLaneGuideRead D hg (c.tapeB v) l) ∧
    (∀ v,v<ALo→v≠S→texEpochRecordLeftRead hg (y.tapeB v)=texEpochRecordLeftRead hg (c.tapeB v)) ∧
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (y.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA z)) := by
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
  obtain ⟨measured,midMode,midA,midB,_midValue,_midFlag,_midClear,midOld,_midOff,_midOutside,midArith,midShort,midSlot,midCue,_midBound⟩:=prefixReceipt
  have fields:=texActualMovingSuccessAdvanceWindowFieldsMaterial hN hw ha hA hp F guide D hg lane guideRaw
    c entry A1 W Bc ALo m n u j K mp np up fit Kp more atA atB layout arithHigh savedLeft rightChart
    arithChart index putFirst putLater allocatedSeed allocated origin guides readFirst readLater guideHeld
    ownsA ownsB writesA writesB counterWrite wholeLease currentFlag corridor arith cueGrant savedGrant
  have final:=texActualMovingSuccessFinishWindowFieldsMaterial hN hw ha hA hp F loB hiB D hg lane E c second prefixSeed mid
    prefixPaid A1 W Bc ALo B0 m n u j K mp np up fit layout arithHigh shortHigh midMode midA midB midOld
    midArith midShort midSlot midCue fields.1 fields.2.1 fields.2.2 ownsA ownsB writesA writesB measured
    nextLease (fun i hi=>(arith i hi).1) shortLease (fun v lo hi=>corridor v lo (by omega)) cueGrant
  exact ⟨final.1,final.2.1,final.2.2.1,final.2.2.2.1⟩

end TwoTapes.Physical.Preparation
