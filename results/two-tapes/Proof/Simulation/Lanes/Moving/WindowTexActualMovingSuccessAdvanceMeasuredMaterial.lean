module
public import WindowTexActualMovingSuccessContinuationTableMaterial
public import WindowTexActualMovingSuccessCueRetireMeasuredMaterial
public import WindowTexOriginalActualMovingAdvanceAfterShift
public import WindowTexActualMovingPostParentLowChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- First 23 physical states of the original successful continuation. The real cue/reset bank and measured increment/next allocated slot are composed before the fresh-cap phase. -/
theorem texActualMovingSuccessAdvanceMeasuredMaterial {q p a b raw r k : Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (F:TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (loB hiB guide:Fin (TexEpochRecordGuideSize r*b)→Bool)
    (D:(Fin (k+1)→Bool)≃Fin r) (hg:0<r) (lane:Fin k)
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
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=22 ∧
    y.headA=A1+Int.ofNat ((j+1)*(K*m)) ∧ y.headB=ALo ∧
    texSlotCounterValue u (fun i=>F.digit (y.tapeB (ALo+Int.ofNat i)))=j+1 ∧
    stationarySlotPayload (by decide : 0<2) (y.tapeA c.headA)=(0:Fin 2) ∧
    texEpochRecordLeftRead hg (y.tapeB S)=false ∧
    (∀ v,stationarySlotOld (by decide : 0<2) (y.tapeA v)=stationarySlotOld (by decide : 0<2) (c.tapeA v)) ∧
    (∀ v,v≠c.headA → y.tapeA v=c.tapeA v) ∧
    (∀ v,v≠c.headB → v≠S → (∀ i<u,v≠ALo+Int.ofNat i) → y.tapeB v=c.tapeB v) ∧
    (∀ i<u,let v:=y.tapeB (ALo+Int.ofNat i);F.lo v=decide (i=0)∧F.hi v=decide (i+1=u)) ∧
    (∀ i<m,let v:=y.tapeB (B0+Int.ofNat i);loB v=decide (i=0)∧hiB v=decide (i+1=m)) ∧
    (∀ i≤4*m,low (y.tapeA (y.headA+Int.ofNat i))=decide (i=0)) ∧
    (∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-2 → texEpochLaneGuideRead D hg (y.tapeB v) lane.castSucc=decide (v=W+Int.ofNat (6*m))) ∧
    paid≤(n+K+12)*m := by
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
  have shortGt:S<B0:=by
    have h:7*m+1+(m-1)+3≤(n+2)*m:=by omega
    have hi:Int.ofNat (7*m+1)+Int.ofNat (m-1)+3≤Int.ofNat ((n+2)*m):=by
      have cast : Int.ofNat (7*m+1)+Int.ofNat (m-1)+3=Int.ofNat (7*m+1+(m-1)+3) :=
        (congrArg (fun z : Int=>z+3) (Int.ofNat_add_ofNat (7*m+1) (m-1))).trans (Int.ofNat_add_ofNat _ _)
      rw [cast]
      exact Int.ofNat_le.mpr h
    change W+Int.ofNat (7*m+1)<B0
    rw [layout] at shortHigh
    omega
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
  have shortBeyond(i:Nat):S<B0+Int.ofNat i:=by
    have nn:(0:Int)≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  have arithAway(i:Nat):ALo+Int.ofNat i≠c.headB∧ALo+Int.ofNat i≠S:=by
    have h:=arithBeyond i
    exact ⟨by rw [atB]; omega,by omega⟩
  have shortAway(i:Nat):B0+Int.ofNat i≠c.headB∧B0+Int.ofNat i≠S:=by
    have h:=shortBeyond i
    exact ⟨by rw [atB]; omega,by omega⟩
  have zChart(i:Nat)(hi:i<u):let w:=z.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u):=by
    dsimp only; rw [zOffB _ (arithAway i).1 (arithAway i).2]; exact arithChart i hi
  have zValue:texSlotCounterValue u (fun i=>F.digit (z.tapeB (ALo+Int.ofNat i)))=j:=by
    rw [←index]; apply texSlotCounterValueCongr; intro i _hi; rw [zOffB _ (arithAway i).1 (arithAway i).2]
  have zRight(v:Int)(lo:z.headB≤v)(hi:v≤Bc-1):guide (z.tapeB v)=decide (v=Bc-1):=(guideRaw _ _ (zRaw v)).trans (rightChart v (wallLt.le.trans (zB ▸ lo)) hi)
  obtain ⟨aRun,am,aA,aB,aTape,aValue,aOld,aOutside,aRuler,aCap⟩:=
    texOriginalActualMovingAdvanceAfterShift F guide z rfl A1 W Bc ALo m n u j K mp np up fit Kp more
      (zA.trans atA) zB layout arithHigh zRight zChart zValue putFirst putLater allocatedSeed allocated origin guides low readFirst readLater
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
  let w:=phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 8 aOut)
  have wA:w.headA=A1+Int.ofNat ((j+1)*(K*m)):=aA
  have wB:w.headB=ALo:=aB
  have wShort(i:Nat)(hi:i<m):let y:=w.tapeB (B0+Int.ofNat i);loB y=decide (i=0)∧hiB y=decide (i+1=m):=by
    dsimp only
    have held : F.oldWord (w.tapeB (B0+Int.ofNat i))=F.oldWord (z.tapeB (B0+Int.ofNat i)):=aOld _
    have l:loB (w.tapeB (B0+Int.ofNat i))=loB (z.tapeB (B0+Int.ofNat i)):=by rw [loOld,loOld,held]
    have h:hiB (w.tapeB (B0+Int.ofNat i))=hiB (z.tapeB (B0+Int.ofNat i)):=by rw [hiOld,hiOld,held]
    rw [l,h,zOffB _ (shortAway i).1 (shortAway i).2]; exact shortChart i hi
  have wCue(v:Int)(lo:W+Int.ofNat (6*m)≤v)(hi:v≤Bc-2):texEpochLaneGuideRead D hg (w.tapeB v) lane.castSucc=decide (v=W+Int.ofNat (6*m)):=by
    have held : F.oldWord (w.tapeB v)=F.oldWord (z.tapeB v) := aOld v
    have payload : stationarySlotPayload (texEpochRecordGuidePos hg) (w.tapeB v)=stationarySlotPayload (texEpochRecordGuidePos hg) (z.tapeB v) := by
      rw [outerOld,outerOld,held]
    have same : texEpochLaneGuideRead D hg (w.tapeB v) lane.castSucc=texEpochLaneGuideRead D hg (z.tapeB v) lane.castSucc := by
      unfold texEpochLaneGuideRead texEpochRecordGuideRead
      rw [payload]
    rw [same]
    have fHeld : texEpochLaneGuideRead D hg (z.tapeB v) lane.castSucc=
        if v=c.headB then true else texEpochLaneGuideRead D hg (c.tapeB v) lane.castSucc:=fGuide v
    rw [fHeld]
    by_cases eq:v=c.headB
    · rw [eq,ite_eq_left rfl]
      exact (decide_eq_true_eq.mpr atB).symm
    · rw [ite_eq_right eq,zeroGuide _ lo hi,decide_eq_false (by rw [←atB]; exact eq)]
  have wTape:w.tapeA=z.tapeA:=aTape
  have wGuideHeld (v:Int):low (w.tapeA v)=low (allocated.tapeA v):=by
    rw [wTape]
    have h : low (z.tapeA v)=low (c.tapeA v):=by
      unfold low texActualMovingStageNavReadMaterial
      rw [zOld v]
    exact h.trans (guideHeld v)
  have chartLow:=texActualMovingPostParentLowChartFromPaintedFrameMaterial A1 (2^u) K m low
    putFirst putLater allocatedSeed allocated w origin guides readFirst readLater wGuideHeld
  have wSlot(i:Nat)(hi:i≤4*m):low (w.tapeA (w.headA+Int.ofNat i))=decide (i=0):=by
    have indexBound:i<K*m:=by have h:8*m≤K*m:=Nat.mul_le_mul_right m Kp; omega
    rw [wA]
    have addr : A1+Int.ofNat ((j+1)*(K*m))+Int.ofNat i=A1+Int.ofNat ((j+1)*(K*m)+i):=by
      have cast : Int.ofNat ((j+1)*(K*m)+i)=Int.ofNat ((j+1)*(K*m))+Int.ofNat i:=(Int.ofNat_add_ofNat _ _).symm
      rw [cast,Int.add_assoc]
    rw [addr]
    exact chartLow (j+1) more i indexBound
  have wArith : ∀ i<u,let v:=w.tapeB (ALo+Int.ofNat i);F.lo v=decide (i=0)∧F.hi v=decide (i+1=u):=aRuler
  have pose:y=phaseSpliceNewCfg 8 aOut:=joinA.atStop
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pose]; exact joinA
  · rw [pose]; exact congrArg (phaseSpliceNewMode 8) am
  · rw [pose]; exact wA
  · rw [pose]; exact wB
  · rw [pose]; exact aValue
  · rw [pose]
    change stationarySlotPayload (by decide : 0<2) (w.tapeA c.headA)=_
    rw [wTape]
    exact fFlag
  · rw [pose]
    change texEpochRecordLeftRead hg (w.tapeB S)=false
    have held:w.tapeB S=z.tapeB S:=aOutside _ (fun i _hi eq=>by have h:=arithBeyond i; omega)
    rw [held]
    exact fClear
  · intro v
    rw [pose]
    change stationarySlotOld (by decide : 0<2) (w.tapeA v)=_
    rw [wTape]
    exact zOld v
  · intro v ne
    rw [pose]
    change w.tapeA v=_
    rw [wTape]
    exact zOff v ne
  · intro v n1 n2 away
    rw [pose]
    exact (aOutside v away).trans (zOffB v n1 n2)
  · rw [pose]; exact wArith
  · rw [pose]; exact wShort
  · intro i hi
    rw [pose]
    exact wSlot i hi
  · rw [pose]; exact wCue
  · dsimp [paid,fPaid]
    rw [show (n+K+12)*m=(n+K+6)*m+6*m from by rw [←Nat.add_mul]]
    omega

end TwoTapes.Physical.Preparation
