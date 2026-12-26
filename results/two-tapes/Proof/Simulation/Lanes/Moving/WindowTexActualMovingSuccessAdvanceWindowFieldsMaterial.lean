module
public import WindowTexOriginalActualShiftRetainedCuePaid
public import WindowTexOriginalActualRetireSavedAndFlag
public import WindowTexActualR6MovingPostFlagTablesMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega
public import WindowTexActualMovingSuccessContinuationTableMaterial
public import WindowTexActualMovingSuccessCueRetireMeasuredMaterial
public import WindowTexOriginalActualMovingAdvanceAfterShift
public import WindowTexActualMovingPostParentLowChartMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Additional exact B window observations at the already measured
first8 successful continuation. Only the selected temporary cue and
saved-left mark can change; all actual raw words and other guides
are held. -/
theorem texActualMovingSuccessCueRetireWindowFieldsMaterial {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (c : Configuration 2 (2*a) (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (W : Int) (m : Nat) (mp : 0<m) (atB : c.headB=W+Int.ofNat (6*m))
    (savedLeft : ∀ i≤m+1,texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat i))=decide (i=m+1))
    (ownsA ownsB writesA writesB : Int→Prop)
    (grantA : ownsA c.headA∧writesA c.headA)
    (leaseB : ∀ i≤m+1,ownsB (c.headB+Int.ofNat i))
    (cueGrant : writesB c.headB) (savedGrant : writesB (W+Int.ofNat (7*m+1))) :
    let cue:=texOriginalActualShiftRetainedCueRows (a:=2*a) D hg lane true
    let flag:=texOriginalActualRetireSavedAndFlagTable (a:=a) hg true
    let T:=phaseSpliceTable cue flag (1:Fin 2) (0:Fin 6)
    let seed:=phaseSpliceOldCfg 6 c
    let paid:=1+(m+4)
    let y:=run T seed paid
    let S:=W+Int.ofNat (7*m+1)
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,∀ j,j≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,z≠S→texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) := by
  intro cue flag T seed paid y S
  have ownB:ownsB c.headB:=by
    have h:=leaseB 0 (Nat.zero_le _)
    change ownsB (c.headB+0) at h
    rw [Int.add_zero] at h
    exact h
  obtain ⟨cm,ca,cb,cA,cMark,cOff,cOther,cLeft,cRaw,cVisits,_⟩:=
    texOriginalActualShiftRetainedCuePaid D hg lane true c entry ownsA ownsB writesB grantA.1 ownB cueGrant
  let cOut:=run cue c 1
  have cueMode:cOut.state=1:=cm
  have earlyCue:∀ t<1,(run cue c t).state≠cOut.state:=by
    intro t ht
    have eq:t=0:=by omega
    subst t
    change c.state≠cOut.state
    rw [cueMode,entry] ; decide
  have cmRun:TexOriginalMeasuredWriteBank cue c 1 cOut ownsA ownsB:=⟨earlyCue,rfl,cVisits⟩
  let x:=phaseSpliceView (0:Fin 2) cOut
  have xA:x.headA=c.headA:=ca
  have xB:x.headB=c.headB:=cb
  have savedNow(i:Nat)(hi:i≤m+1):texEpochRecordLeftRead hg (x.tapeB (x.headB+Int.ofNat i))=decide (i=m+1):=by
    rw [xB]
    exact (cLeft _).trans (savedLeft i hi)
  obtain ⟨measF,fMode,fA,fB,fClear,fFlag,fOld,fOff,fOffB,fGuide,fRaw⟩:=
    texOriginalActualRetireSavedAndFlag D hg true x rfl c.headA W m mp xA (xB.trans atB) savedNow
      ownsA ownsB writesA writesB grantA (fun i hi=>by rw [xB]; exact leaseB i hi) savedGrant
  let fOut:=run flag (phaseSpliceView (0:Fin 6) cOut) (m+4)
  have fRun:TexOriginalMeasuredWriteBank flag (phaseSpliceView (0:Fin 6) cOut) (m+4) fOut ownsA ownsB:=measF
  have joined:=texOriginalMeasuredWriteBankAppend cue flag c cOut (0:Fin 6) fOut 1 (m+4) (by omega) ownsA ownsB cmRun fRun
  rw [cueMode] at joined
  have pose:y=phaseSpliceNewCfg 2 fOut:=joined.atStop
  refine ⟨?_,?_,?_⟩
  · intro z
    rw [pose]
    exact (fRaw z).trans (cRaw z)
  · intro z j ne
    rw [pose]
    exact (fGuide z j).trans (cOther z j ne)
  · intro z ne
    rw [pose]
    change texEpochRecordLeftRead hg (fOut.tapeB z)=_
    have off:fOut.tapeB z=cOut.tapeB z:=fOffB z ne
    exact (congrArg (texEpochRecordLeftRead hg) off).trans (cLeft z)

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Additional exact physical W-window custody through the measured
successful first23 prefix. Arithmetic writes are confined to their
actual strip at/above ALo, not to the W raw/guide window. -/
theorem texActualMovingSuccessAdvanceWindowFieldsMaterial {q p a b raw r k : Nat}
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
    (∀ v,v<ALo→stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB v)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB v)) ∧
    (∀ v,v<ALo→∀ l,l≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB v) l=texEpochLaneGuideRead D hg (c.tapeB v) l) ∧
    (∀ v,v<ALo→v≠S→texEpochRecordLeftRead hg (y.tapeB v)=texEpochRecordLeftRead hg (c.tapeB v)) := by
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
  have pose:y=phaseSpliceNewCfg 8 aOut:=joinA.atStop
  have fields:=texActualMovingSuccessCueRetireWindowFieldsMaterial D hg lane c entry W m mp atB savedLeft ownsA ownsB writesA writesB
      ⟨park,currentFlag⟩ (fun i hi=>by rw [atB]; exact savedLease i hi) (by rw [atB]; exact cueGrant) savedGrant
  have held(v:Int)(lo:v<ALo):aOut.tapeB v=z.tapeB v:=by
    apply aOutside
    intro i hi eq
    have nn:(0:Int)≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  refine ⟨?_,?_,?_⟩
  · intro v lo
    rw [pose]
    change stationarySlotOld (texEpochRecordGuidePos hg) (aOut.tapeB v)=_
    rw [held v lo]
    exact fields.1 v
  · intro v lo l ne
    rw [pose]
    change texEpochLaneGuideRead D hg (aOut.tapeB v) l=_
    rw [held v lo]
    exact fields.2.1 v l ne
  · intro v lo ne
    rw [pose]
    change texEpochRecordLeftRead hg (aOut.tapeB v)=_
    rw [held v lo]
    exact fields.2.2 v ne

end TwoTapes.Physical.Preparation
