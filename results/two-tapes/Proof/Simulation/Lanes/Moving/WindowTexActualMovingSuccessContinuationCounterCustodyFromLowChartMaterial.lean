module
public import WindowTexActualMovingSuccessAdvanceWindowFieldsMaterial
public import WindowTexOriginalActualMovingAdvanceAfterShiftFromLowChart
import Lean.Elab.Tactic.Omega
public import WindowTexActualMovingSuccessContinuationWindowFieldsMaterial
public import WindowTexActualMovingSuccessFreshFullBExteriorMaterial
public import WindowTexActualMovingSuccessAdvanceMeasuredMaterialFromLowChart

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingSuccessAdvanceCounterCustodyFromLowChartMaterial {q p a b raw r k : Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (F:TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (guide:Fin (TexEpochRecordGuideSize r*b)→Bool)
    (D:(Fin (k+1)→Bool)≃Fin r) (hg:0<r) (lane:Fin k)
    (guideRaw:∀x y,stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y→guide x=guide y)
    (c:Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b)) (entry:c.state=0)
    (A1 W Bc ALo:Int) (m n u j K:Nat) (mp:0<m) (np:10≤n) (up:0<u) (fit:u≤2*m) (Kp:8≤K)
    (more:j+1<2^u) (atA:c.headA=A1+Int.ofNat (j*(K*m))) (atB:c.headB=W+Int.ofNat (6*m))
    (layout:Bc=W+Int.ofNat ((n+2)*m)) (arithHigh:ALo+Int.ofNat (u-1)=Bc-2)
    (savedLeft:∀ i≤m+1,texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat i))=decide (i=m+1))
    (rightChart:∀ z,W+Int.ofNat (6*m)≤z→z≤Bc-1 →guide (c.tapeB z)=decide (z=Bc-1))
    (arithChart:∀ i<u,let w:=c.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u))
    (index:texSlotCounterValue u (fun i=>F.digit (c.tapeB (ALo+Int.ofNat i)))=j)
    (allocatedBase : Int) (allocated : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (origin:allocatedBase=A1)
    (paintedLow:∀ i<2^u,∀ t<K*m,
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (allocated.tapeA (allocatedBase+Int.ofNat (i*(K*m)+t)))))=decide (t=0))
    (guideHeld:∀ z,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA z)))=
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (allocated.tapeA z))))
    (ownsA ownsB writesA writesB counterWrite:Int→Prop)
    (wholeLease:∀ i<2^u,∀ t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (currentFlag:writesA c.headA)
    (corridor:∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-1 → ownsB z)
    (arith:∀ i<u,ownsB (ALo+Int.ofNat i)∧counterWrite (ALo+Int.ofNat i))
    (cueGrant:writesB (W+Int.ofNat (6*m))) (savedGrant:writesB (W+Int.ofNat (7*m+1))) :
    let low:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let cue:=texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane true
    let flag:=texOriginalActualRetireSavedAndFlagTable (a:=TexSelectedAllocatorFullA p a) hg true
    let advance:=texOriginalActualMovingAdvanceAfterShiftTable F guide low
    let first:=phaseSpliceTable cue flag (1:Fin 2) (0:Fin 6)
    let T:=phaseSpliceTable first advance (7:Fin 8) (0:Fin 15)
    let S:=W+Int.ofNat (7*m+1)
    let fPaid:=m+4
    let aPaid:=((Bc-1)-S).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u+(1+K*m)
    let paid:=1+fPaid+aPaid
    let seed:=phaseSpliceOldCfg 15 (phaseSpliceOldCfg 6 c)
    let y:=run T seed paid
    (∀ v,v≠c.headB→v≠S→F.oldWord (y.tapeB v)=F.oldWord (c.tapeB v)) ∧
    (∀ i<u,let v:=y.tapeB (ALo+Int.ofNat i);F.lo v=decide (i=0)∧F.hi v=decide (i+1=u)) := by
  intro low cue flag advance first T S fPaid aPaid paid seed y
  have park:ownsA c.headA:=by rw [atA]; simpa using wholeLease j (by omega) 0 (Nat.mul_pos (by omega) mp)
  have spanNat:12*m≤(n+2)*m:=Nat.mul_le_mul_right m (by omega)
  have headNat:7*m+1+2≤(n+2)*m:=by omega
  have headInt:Int.ofNat (7*m+1)+2≤Int.ofNat ((n+2)*m):=by
    exact (show Int.ofNat (7*m+1)+2=Int.ofNat (7*m+1+2) from Int.ofNat_add_ofNat _ _).le.trans (Int.ofNat_le.mpr headNat)
  have upto:S≤Bc-2:=by
    change W+Int.ofNat (7*m+1)≤Bc-2
    rw [layout]
    omega
  have aNat:7*m+1+(u-1)+3≤(n+2)*m:=by omega
  have aInt:Int.ofNat (7*m+1)+Int.ofNat (u-1)+3≤Int.ofNat ((n+2)*m):=by
    have cast : Int.ofNat (7*m+1)+Int.ofNat (u-1)+3=Int.ofNat (7*m+1+(u-1)+3) :=
      (congrArg (fun z : Int=>z+3) (Int.ofNat_add_ofNat (7*m+1) (u-1))).trans (Int.ofNat_add_ofNat _ _)
    rw [cast]
    exact Int.ofNat_le.mpr aNat
  have aLo:S<ALo:=by
    change W+Int.ofNat (7*m+1)<ALo
    rw [layout] at arithHigh
    omega
  have wallLt:W+Int.ofNat (6*m)<S:=by
    change W+Int.ofNat (6*m)<W+Int.ofNat (7*m+1)
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) _
  have savedScope(i:Nat)(hi:i≤m+1):W+Int.ofNat (6*m)+Int.ofNat i≤S:=by
    have h:Int.ofNat i≤Int.ofNat (m+1):=Int.ofNat_le.mpr hi
    have e : Int.ofNat (6*m)+Int.ofNat (m+1)=Int.ofNat (7*m+1) := by
      calc
        _=Int.ofNat (6*m+(m+1)):=Int.ofNat_add_ofNat _ _
        _=Int.ofNat (7*m+1):=congrArg Int.ofNat (by omega)
    change W+Int.ofNat (6*m)+Int.ofNat i≤W+Int.ofNat (7*m+1)
    omega
  have savedLease(i:Nat)(hi:i≤m+1):ownsB (W+Int.ofNat (6*m)+Int.ofNat i):=by
    have nn:(0:Int)≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
    exact corridor _ (by omega) (by have h:=savedScope i hi; omega)
  obtain ⟨joinF,firstMode,fA,fB,fFlag,fClear,zOld,zOff,zRaw,zOffB,fGuide⟩:=
    texActualMovingSuccessCueRetireMeasuredMaterial D hg lane c entry W m mp atB savedLeft ownsA ownsB writesA writesB
      ⟨park,currentFlag⟩ (fun i hi=>by rw [atB]; exact savedLease i hi) (by rw [atB]; exact cueGrant) savedGrant
  let firstOut:=run first (phaseSpliceOldCfg 6 c) (1+fPaid)
  let z:=phaseSpliceView (0:Fin 2) firstOut
  have zA:z.headA=c.headA:=fA
  have zB:z.headB=S:=fB
  have zOld(v:Int):stationarySlotOld (by decide : 0<2) (z.tapeA v)=stationarySlotOld (by decide : 0<2) (c.tapeA v):=zOld v
  have zOff(v:Int)(ne:v≠c.headA):z.tapeA v=c.tapeA v:=zOff v ne
  have zRaw(v:Int):stationarySlotOld (texEpochRecordGuidePos hg) (z.tapeB v)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB v):=zRaw v
  have zOffB(v:Int)(ne1:v≠c.headB)(ne2:v≠S):z.tapeB v=c.tapeB v:=zOffB v ne1 ne2
  have arithBeyond(i:Nat):S<ALo+Int.ofNat i:=by
    have nn:(0:Int)≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  have arithAway(i:Nat):ALo+Int.ofNat i≠c.headB∧ALo+Int.ofNat i≠S:=by
    have h:=arithBeyond i
    exact ⟨by rw [atB]; omega,by omega⟩
  have zChart(i:Nat)(hi:i<u):let w:=z.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u):=by
    dsimp only; rw [zOffB _ (arithAway i).1 (arithAway i).2]; exact arithChart i hi
  have zValue:texSlotCounterValue u (fun i=>F.digit (z.tapeB (ALo+Int.ofNat i)))=j:=by
    rw [←index]; apply texSlotCounterValueCongr; intro i _hi; rw [zOffB _ (arithAway i).1 (arithAway i).2]
  have zRight(v:Int)(lo:z.headB≤v)(hi:v≤Bc-1):guide (z.tapeB v)=decide (v=Bc-1):=(guideRaw _ _ (zRaw v)).trans (rightChart v (wallLt.le.trans (zB ▸ lo)) hi)
  obtain ⟨aRun,am,aA,aB,aTape,aValue,aOld,aOutside,aRuler,aCap⟩:=
    texOriginalActualMovingAdvanceAfterShiftFromLowChart F guide z rfl A1 W Bc ALo m n u j K mp np up fit Kp more
      (zA.trans atA) zB layout arithHigh zRight zChart zValue allocatedBase allocated origin low paintedLow
      (fun v=>by unfold low texActualMovingStageNavReadMaterial; rw [zOld v]; exact guideHeld v)
      ownsA ownsB counterWrite (zA.symm ▸ park) (fun v lo hi=>corridor v (wallLt.le.trans (zB ▸ lo)) hi) arith wholeLease
  have clockA:((Bc-1)-z.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u+(1+K*m)=aPaid:=by rw [zB]
  rw [clockA] at aRun am aA aB aTape aValue aOld aOutside aRuler aCap
  let aOut:=run advance (phaseSpliceView (0:Fin 15) firstOut) aPaid
  have aRunActual:TexOriginalMeasuredWriteBank advance (phaseSpliceView (0:Fin 15) firstOut) aPaid aOut ownsA ownsB:=aRun
  have joinA:=texOriginalMeasuredWriteBankAppend first advance (phaseSpliceOldCfg 6 c) firstOut 0 aOut (1+fPaid) aPaid (by dsimp [aPaid]; omega)
    ownsA ownsB joinF aRunActual
  have firstStop:firstOut.state=7:=firstMode
  rw [firstStop] at joinA
  have pose:y=phaseSpliceNewCfg 8 aOut:=joinA.atStop
  refine ⟨?_,?_⟩
  · intro v ne1 ne2
    rw [pose]
    exact (aOld v).trans (congrArg F.oldWord (zOffB v ne1 ne2))
  · rw [pose]
    exact aRuler

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingSuccessContinuationCounterCustodyFromLowChartMaterial {q p a b raw r k g:Nat}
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
    (allocatedBase : Int) (allocated : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (origin:allocatedBase=A1)
    (paintedLow:∀ i<2^u,∀ t<K*m,
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (allocated.tapeA (allocatedBase+Int.ofNat (i*(K*m)+t)))))=decide (t=0))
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
    (∀ v,v≠W+Int.ofNat (6*m)→v≠S→F.oldWord (y.tapeB v)=F.oldWord (c.tapeB v)) ∧
    (∀ i<u,let v:=y.tapeB (ALo+Int.ofNat i);F.lo v=decide (i=0)∧F.hi v=decide (i+1=u)) ∧
    (∀ i<m,let v:=y.tapeB (B0+Int.ofNat i);loB v=decide (i=0)∧hiB v=decide (i+1=m)) := by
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
    texActualMovingSuccessAdvanceMeasuredMaterialFromLowChart hN hw ha hA hp F loB hiB guide D hg lane loRead hiRead outerRead loOld hiOld outerOld guideRaw
      c entry A1 W Bc ALo B0 m n u j K mp np up fit Kp more atA atB layout arithHigh shortHigh zeroGuide savedLeft rightChart
      arithChart shortChart index allocatedBase allocated origin paintedLow guideHeld
      ownsA ownsB writesA writesB counterWrite wholeLease currentFlag corridor arith cueGrant savedGrant
  obtain ⟨measured,midMode,midA,midB,_midValue,_midFlag,_midClear,midOld,_midOff,_midOutside,midArith,midShort,midSlot,midCue,_midBound⟩:=prefixReceipt
  have fields:=texActualMovingSuccessAdvanceCounterCustodyFromLowChartMaterial hN hw ha hA hp F guide D hg lane guideRaw
    c entry A1 W Bc ALo m n u j K mp np up fit Kp more atA atB layout arithHigh savedLeft rightChart
    arithChart index allocatedBase allocated origin paintedLow guideHeld
    ownsA ownsB writesA writesB counterWrite wholeLease currentFlag corridor arith cueGrant savedGrant
  have ext:=texActualMovingSuccessFreshFullBExteriorMaterial hN hw ha hA hp F loB hiB D hg lane E second prefixSeed mid
    prefixPaid A1 W Bc ALo B0 m n u j K mp np up fit layout arithHigh shortHigh midMode midA midB
    midArith midShort midSlot midCue ownsA ownsB writesA writesB measured
    nextLease (fun i hi=>(arith i hi).1) shortLease (fun v lo hi=>corridor v lo (by omega)) cueGrant
  have wallBelow:W+Int.ofNat (6*m)<ALo:=by
    have bound:6*m+(u-1)+3≤(n+2)*m:=by
      have q:12*m≤(n+2)*m:=Nat.mul_le_mul_right m (by omega)
      omega
    have cast:Int.ofNat (6*m+(u-1)+3)=Int.ofNat (6*m)+Int.ofNat (u-1)+3:=by
      calc
        _=Int.ofNat (6*m+(u-1))+3:=(Int.ofNat_add_ofNat _ 3).symm
        _=Int.ofNat (6*m)+Int.ofNat (u-1)+3:=congrArg (fun z:Int=>z+3) (Int.ofNat_add_ofNat _ _).symm
    have h:Int.ofNat (6*m+(u-1)+3)≤Int.ofNat ((n+2)*m):=Int.ofNat_le.mpr bound
    rw [cast] at h
    omega
  have shortBelow:W+Int.ofNat (6*m)<B0:=by
    have bound:6*m+(m-1)+3≤(n+2)*m:=by
      have q:12*m≤(n+2)*m:=Nat.mul_le_mul_right m (by omega)
      omega
    have cast:Int.ofNat (6*m+(m-1)+3)=Int.ofNat (6*m)+Int.ofNat (m-1)+3:=by
      calc
        _=Int.ofNat (6*m+(m-1))+3:=(Int.ofNat_add_ofNat _ 3).symm
        _=Int.ofNat (6*m)+Int.ofNat (m-1)+3:=congrArg (fun z:Int=>z+3) (Int.ofNat_add_ofNat _ _).symm
    have h:Int.ofNat (6*m+(m-1)+3)≤Int.ofNat ((n+2)*m):=Int.ofNat_le.mpr bound
    rw [cast] at h
    omega
  refine ⟨?_,?_,?_⟩
  · intro v wall saved
    have rawMid:F.oldWord (mid.tapeB v)=F.oldWord (c.tapeB v):=fields.1 v (by rw [atB]; exact wall) saved
    exact (congrArg F.oldWord (ext v wall)).trans rawMid
  · intro i hi
    have nn:0≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
    have away:ALo+Int.ofNat i≠W+Int.ofNat (6*m):=by omega
    have eq:y.tapeB (ALo+Int.ofNat i)=mid.tapeB (ALo+Int.ofNat i):=ext _ away
    exact ⟨(congrArg F.lo eq).trans (midArith i hi).1,(congrArg F.hi eq).trans (midArith i hi).2⟩
  · intro i hi
    have nn:0≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
    have away:B0+Int.ofNat i≠W+Int.ofNat (6*m):=by omega
    have eq:y.tapeB (B0+Int.ofNat i)=mid.tapeB (B0+Int.ofNat i):=ext _ away
    exact ⟨(congrArg loB eq).trans (midShort i hi).1,(congrArg hiB eq).trans (midShort i hi).2⟩

end TwoTapes.Physical.Preparation
