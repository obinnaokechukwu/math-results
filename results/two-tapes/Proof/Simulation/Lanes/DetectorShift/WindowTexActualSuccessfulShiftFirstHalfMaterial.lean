module
public import WindowTexActualSuccessfulShiftNamedBanksMaterial
public import WindowTexActualSuccessfulShiftLanePrefixRawMaterial
public import WindowTexOriginalActualSuccessfulShiftMiddle
public import WindowTexOriginalActualSuccessfulShiftTail
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Attained prefix12 and middle38 of the original actual lane, preserving
all data and exterior observations needed by the tail23; no shifted chart
is assumed. The resulting 50-mode bank and both paid lengths are exact. -/
theorem texActualSuccessfulShiftFirstHalfMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (slotLow shortHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (lowOld : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y→slotLow x=slotLow y)
    (highOld : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y→shortHigh x=shortHigh y)
    (lowRaw : ∀ x y,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) x)=texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) y)→slotLow x=slotLow y)
    (highRaw : ∀ x y,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) x)=texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) y)→shortHigh x=shortHigh y)
    (rightFactor : ∀ x y,stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y→parentRight x=parentRight y)
    (c : Configuration 73 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (Aj W Bc : Int) (m used n K : Nat) (mp : 0<m) (fit : used≤m) (np : 10≤n) (Kp : 8≤K)
    (atA : c.headA=Aj) (atB : c.headB=W+Int.ofNat (6*m)) (layout : Bc=W+Int.ofNat ((n+2)*m))
    (prefixChart : ∀ i<m,let w:=c.tapeA (Aj+Int.ofNat i); (texEpochIncomingSlotDatum hp E w lane).2=decide (i<used) ∧ shortHigh w=decide (i+1=m))
    (lowChart : ∀ i≤7*m,slotLow (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (bChart : ∀ i<m,let y:=c.tapeB (signedRulerAddress (Bc-2) .left i); highB y=decide (i=0) ∧ lowB y=decide (i+1=m))
    (zeroOutside : ∀ z,W+Int.ofNat (6*m)<z→z≤Bc-2 →texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=false)
    (rightChart : ∀ z,W≤z→z≤Bc-1 →parentRight (c.tapeB z)=decide (z=Bc-1))
    (leftChart : ∀ z,W≤z→z≤W+Int.ofNat (6*m)→texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (ownsA ownsB writesA writesB : Int→Prop)
    (wholeLease : ∀ i<K*m,ownsA (Aj+Int.ofNat i))
    (emitGrant : ∀ i<m,writesA (Aj+Int.ofNat i))
    (stageGrant : ∀ i≤6*m,writesA (Aj+Int.ofNat (m+i)))
    (bLease : ∀ z,W≤z→z≤Bc-1 → ownsB z)
    (wGrant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let a12:=texActualShiftLanePrefix12Material hp hd hh hr hg D E lane shortHigh parentRight
    let middle:=texActualShiftLaneMiddle38Material (p:=p) (a:=a) (b:=b) D hg lane slotLow shortHigh highB lowB
    let a50:=phaseSpliceTable a12 middle (11:Fin 12) (0:Fin 38)
    let c2:=phaseSpliceView (0:Fin 2) c
    let pSeed:=phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c2))
    let pPaid:=(6*m+1)+m+1+(((Bc-1)-(W+Int.ofNat used)).toNat+1+1+1)
    let pOut:=run a12 pSeed pPaid
    let mxSeed:=phaseSpliceView (0:Fin 38) pOut
    let mPaid:=6*(m+m)+1+(7*m+1+m+1)+1+(((Bc-2)-(W+Int.ofNat used)).toNat+1+1)
    let mOut:=run middle mxSeed mPaid
    let z:=phaseSpliceView (0:Fin 3) (phaseSpliceNewCfg 12 mOut)
    TexOriginalMeasuredWriteBank a50 (phaseSpliceOldCfg 38 pSeed) (pPaid+mPaid) (phaseSpliceNewCfg 12 mOut) ownsA ownsB ∧
    mOut.state=37 ∧ z.headA=Aj+Int.ofNat m ∧ z.headB=W+Int.ofNat used ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (z.tapeA (Aj+Int.ofNat (m+i)))=decide (i=0∨i=6*m)) ∧
    (∀ i<used,texEpochIncomingSlotDatum hp E (z.tapeA (Aj+Int.ofNat i)) lane=
      ((texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) lane).1,true)) ∧
    (∀ i<m,(texEpochIncomingSlotDatum hp E (z.tapeA (Aj+Int.ofNat i)) lane).2=decide (i<used)) ∧
    (∀ j≠lane,∀ v,texEpochIncomingSlotDatum hp E (z.tapeA v) j=texEpochIncomingSlotDatum hp E (c.tapeA v) j) ∧
    (∀ v,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (z.tapeA v))=
      texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA v))) ∧
    (∀ v,stationarySlotOld (texEpochRecordGuidePos hg) (z.tapeB v)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB v)) ∧
    (∀ v,texEpochRecordLeftRead hg (z.tapeB v)=texEpochRecordLeftRead hg (c.tapeB v)) ∧
    (∀ v j,j≠lane.castSucc→texEpochLaneGuideRead D hg (z.tapeB v) j=texEpochLaneGuideRead D hg (c.tapeB v) j) ∧
    (∀ v,W≤v→v≤W+Int.ofNat (6*m)→texEpochLaneGuideRead D hg (z.tapeB v) lane.castSucc=false) ∧
    (∀ v,v<W∨W+Int.ofNat (6*m)<v→z.tapeB v=c.tapeB v) ∧
    pPaid≤(n+13)*m ∧ mPaid≤(n+26)*m := by
  intro a12 middle a50 c2 pSeed pPaid pOut mxSeed mPaid mOut z
  have sizeCap:12*m≤(n+2)*m:=Nat.mul_le_mul_right m (by omega)
  have localB: W+Int.ofNat (8*m)≤Bc-1 := by
    rw [layout]
    change W+((8*m:Nat):Int)≤W+(((n+2)*m:Nat):Int)-1
    omega
  have local6: W+Int.ofNat (6*m)≤Bc-1 := by
    have small : W+Int.ofNat (6*m)≤W+Int.ofNat (8*m) := by
      change W+((6*m:Nat):Int)≤W+((8*m:Nat):Int)
      omega
    exact small.trans localB
  have pLeft(i : Nat)(hi:i≤6*m):texEpochRecordLeftRead hg (c2.tapeB (W+Int.ofNat i))=decide (i=0) := by
    have lo : W≤W+Int.ofNat i := by
      change W≤W+(i:Int)
      omega
    have hi' : W+Int.ofNat i≤W+Int.ofNat (6*m) := by
      change W+(i:Int)≤W+((6*m:Nat):Int)
      omega
    exact (leftChart _ lo hi').trans (decide_eq_decide.mpr (by
      change W+(i:Int)=W ↔ i=0
      omega))
  obtain ⟨pMeasured,pMode,pA,pB,pEmit,pValid,pKeep,pOther,pOffA,pCue,pOtherB,pLeftB,pRawB,pOffB,pBound⟩:=
    texActualSuccessfulShiftLanePrefixRawMaterial hp hd hh hr hg hA D E lane shortHigh parentRight rightFactor c2 rfl Aj W Bc m used n mp fit (by omega)
      atA atB layout pLeft prefixChart zeroOutside rightChart ownsA ownsB writesA writesB
      (fun i hi=>⟨wholeLease i (by have cap:=Nat.mul_le_mul_right m Kp; omega),emitGrant i hi⟩)
      (wholeLease m (by have cap:=Nat.mul_le_mul_right m Kp; omega))
      (fun z lo hi=>bLease z lo (hi.elim id (fun h=>h.trans local6))) wGrant
  let x:=phaseSpliceView (0:Fin 2) pOut
  have pRawA(z : Int):texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (x.tapeA z))=
      texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z)):=pKeep z
  have shortNow(i : Nat)(hi:i<m):shortHigh (x.tapeA (Aj+Int.ofNat i))=decide (i+1=m):=
    (highRaw _ _ (pRawA _)).trans (prefixChart i hi).2
  have bNow(i : Nat)(hi:i<m):let v:=x.tapeB (signedRulerAddress x.headB .left i); highB v=decide (i=0)∧lowB v=decide (i+1=m):=by
    dsimp only
    rw [show x.headB=Bc-2 from pB]
    have away:W+Int.ofNat (6*m)<signedRulerAddress (Bc-2) .left i:=by
      unfold signedRulerAddress
      simp only [Motion.delta,Int.neg_mul,Int.one_mul]
      rw [layout]
      change W+((6*m:Nat):Int)<W+(((n+2)*m:Nat):Int)-2+ -(i:Int)
      omega
    have oldAt : x.tapeB (signedRulerAddress (Bc-2) .left i)=c.tapeB (signedRulerAddress (Bc-2) .left i) :=
      pOffB _ (Or.inr away)
    rw [oldAt]
    exact bChart i hi
  have cueNow (v : Int) (lo : W+Int.ofNat used≤v) (hi : v≤x.headB) :
      texEpochLaneGuideRead D hg (x.tapeB v) lane.castSucc=decide (v=W+Int.ofNat used) := by
    have usedLower : W≤W+Int.ofNat used := by
      change W≤W+(used:Int)
      omega
    have upper : v≤Bc-2 := by
      rw [show x.headB=Bc-2 from pB] at hi
      exact hi
    exact pCue v (usedLower.trans lo) upper
  obtain ⟨mMeasured,mMode,mA,mB,mCap,mRawA,mOffA,mZero,mOffB,mOtherB,mLeftB,mRawB,mBound⟩:=
    texOriginalActualSuccessfulShiftMiddle D hg lane slotLow shortHigh highB lowB lowOld highOld x rfl Aj W Bc m K n used mp Kp (by omega) fit pA pB layout
      bNow (fun i hi=>(lowRaw _ _ (pRawA _)).trans (lowChart i hi)) shortNow cueNow
      ownsA ownsB writesA writesB wholeLease stageGrant
      (fun i hi=>by
        rw [show x.headB=Bc-2 from pB]
        apply bLease
        · unfold signedRulerAddress
          simp only [Motion.delta,Int.neg_mul,Int.one_mul]
          rw [layout]
          change W≤W+(((n+2)*m:Nat):Int)-2+ -(i:Int)
          omega
        · unfold signedRulerAddress
          simp only [Motion.delta,Int.neg_mul,Int.one_mul]
          change Bc-2+ -(i:Int)≤Bc-1
          omega)
      (fun v lo hi=>by
        have usedLower : W≤W+Int.ofNat used := by change W≤W+(used:Int); omega
        exact bLease v (usedLower.trans lo) (by rw [show x.headB=Bc-2 from pB] at hi; omega)) (wGrant _ (by omega))
  rw [show x.headB=Bc-2 from pB] at mMeasured mMode mA mB mCap mRawA mOffA mZero mOffB mOtherB mLeftB mRawB mBound
  have mSeedExact : phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 (texFixedForwardPairSeed 5 x))))=mxSeed:=rfl
  rw [mSeedExact] at mMeasured mMode mA mB mCap mRawA mOffA mZero mOffB mOtherB mLeftB mRawB
  have joinM:=texOriginalMeasuredWriteBankAppend a12 middle pSeed pOut (0:Fin 38) mOut pPaid mPaid (by dsimp [mPaid]; omega) ownsA ownsB pMeasured mMeasured
  have pModeExact : pOut.state=11 := pMode
  rw [pModeExact] at joinM
  have zRawA(v : Int):texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (z.tapeA v))=
      texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA v)):=by
    change texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (mOut.tapeA v))=_
    have eq : stationarySlotOld (by decide : 0<2) (mOut.tapeA v)=stationarySlotOld (by decide : 0<2) (x.tapeA v) := mRawA v
    rw [eq]
    exact pRawA v
  have zRawB(v : Int):stationarySlotOld (texEpochRecordGuidePos hg) (z.tapeB v)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB v):=(mRawB v).trans (pRawB v)
  have zLeft(v : Int):texEpochRecordLeftRead hg (z.tapeB v)=texEpochRecordLeftRead hg (c.tapeB v):=(mLeftB v).trans (pLeftB v)
  have emittedUnchanged(i : Nat)(hi:i<m):mOut.tapeA (Aj+Int.ofNat i)=pOut.tapeA (Aj+Int.ofNat i):=
    mOffA _ (fun l hl eq=>by change Aj+(i:Int)=Aj+((m+l:Nat):Int) at eq; omega)
  have zCleared(v : Int)(lo:W≤v)(hi:v≤W+Int.ofNat (6*m)) :
      texEpochLaneGuideRead D hg (z.tapeB v) lane.castSucc=false := by
    have boundary : W+Int.ofNat (6*m)≤Bc-2 := by
      rw [layout]
      change W+((6*m:Nat):Int)≤W+(((n+2)*m:Nat):Int)-2
      omega
    by_cases after:W+Int.ofNat used≤v
    · exact mZero v after (hi.trans boundary)
    · change texEpochLaneGuideRead D hg (mOut.tapeB v) lane.castSucc=false
      have oldAt : mOut.tapeB v=x.tapeB v :=
        mOffB v (by intro eq; rw [eq] at after; exact after le_rfl)
      rw [oldAt]
      exact (pCue v lo (hi.trans boundary)).trans (decide_eq_false (by intro eq; rw [eq] at after; exact after le_rfl))
  have zOffB(v : Int)(away:v<W∨W+Int.ofNat (6*m)<v):z.tapeB v=c.tapeB v := by
    have usedRange : W≤W+Int.ofNat used ∧ W+Int.ofNat used≤W+Int.ofNat (6*m) := by
      change W≤W+(used:Int) ∧ W+(used:Int)≤W+((6*m:Nat):Int)
      omega
    have ne : v≠W+Int.ofNat used := by
      intro eq; rw [eq] at away
      exact away.elim (fun h=>not_lt_of_ge usedRange.1 h) (fun h=>not_lt_of_ge usedRange.2 h)
    exact (mOffB v ne).trans (pOffB v away)
  refine ⟨joinM,mMode,mA,mB,mCap,?_,?_,?_,zRawA,zRawB,zLeft,?_,zCleared,zOffB,pBound,mBound⟩
  · intro i hi
    change texEpochIncomingSlotDatum hp E (mOut.tapeA (Aj+Int.ofNat i)) lane=_
    rw [emittedUnchanged i (by omega)]
    exact pEmit i hi
  · intro i hi
    change (texEpochIncomingSlotDatum hp E (mOut.tapeA (Aj+Int.ofNat i)) lane).2=_
    rw [emittedUnchanged i hi]
    exact pValid i hi
  · intro j hj v
    exact (texOriginalActualStageDatumFromOldA hp E j _ _ (mRawA v)).trans (pOther j hj v)
  · intro v j hj
    exact (mOtherB v j hj).trans (pOtherB v j hj)

end TwoTapes.Physical.Preparation
