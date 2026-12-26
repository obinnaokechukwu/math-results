module
public import WindowTexActualInitialMovingReadyPrefixMaterial
public import WindowTexActualInitialMovingFreshShortAtHighMaterial
public import WindowTexActualMovingFreshCapFromShortHighMaterial
public import WindowTexOriginalActualActiveStageRewindsAndConsumesNear
public import WindowTexOriginalActualCounterReturnBoth
public import WindowTexOriginalMeasuredWriteBankAppend
public import WindowTexActualFirstCounterReadyRetMeasuredMaterial
public import WindowTexCounterActualArbitrarySlotDecision
public import WindowTexActualFirstMovingReadyClockCapMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualR6ConcreteFirstCounterMovingPreparationBanksMaterial
public import WindowTexActualEnlargedFirstMovingReadyGrantsMaterial
public import WindowTexActualEnlargedFirstMovingCounterWriteGrantMaterial
public import WindowTexActualConcreteMovingSuccessCounterFactorsMaterial
public import WindowTexActualSelectedFirstMovingDecisionAtReachedMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual distinct same-width first moving ready28, genuine A2/W+m
inlet, same old paid short/cap prefix, one counter low digit
written on the genuine already paid return row. Final head and
terminal remain literal; only the actual arithmetic digit differs
from the inlet B tape. -/
theorem texActualFirstCounterMovingReadyMeasuredMaterial {p a b r k g raw : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (E : Fin p≃TexOriginalLogicalRecord k g)
    (loB hiB guide : Fin (TexEpochRecordGuideSize r*b) → Bool)
    (F : TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (guideFactor : ∀ x y,stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y → guide x=guide y)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (W B0 Bc ALo : Int) (m n u : Nat) (mp : 0<m) (np : 10≤n) (up : 0<u)
    (lowAway : W+Int.ofNat (6*m)<ALo) (arithHigh : ALo+Int.ofNat (u-1)=Bc-2)
    (arithChart : ∀ i<u,let w:=c.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u))
    (counterZero : texSlotCounterValue u (fun i=>F.digit (c.tapeB (ALo+Int.ofNat i)))=0)
    (atB : c.headB=W+Int.ofNat m) (layout : Bc=W+Int.ofNat ((n+2)*m))
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (shortChart : ∀ i<m,let w:=c.tapeB (B0+Int.ofNat i); loB w=decide (i=0)∧hiB w=decide (i+1=m))
    (slotChart : ∀ i≤4*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (c.tapeA (c.headA+Int.ofNat i))))=decide (i=0))
    (wallChart : ∀ z,c.headB≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (rightChart : ∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (zero : ∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=false)
    (ownsA ownsB writesA writesB : Int → Prop)
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i)∧writesA (c.headA+Int.ofNat i))
    (shortLease : ∀ i<m,ownsB (B0+Int.ofNat i))
    (leaseB : ∀ z,c.headB≤z → z≤Bc-1 → ownsB z)
    (grant : writesB (W+Int.ofNat (6*m))) (lowGrant : writesB ALo) :
    let wall:=texOriginalActualShiftChildRightSeek (a:=TexActualSuccessShiftA p a) (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
    let cue:=texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane true
    let near:=texOriginalRetainedSeekParentRight (a:=TexActualSuccessShiftA p a) guide
    let high:=phaseSpliceTable near (texOriginalRetainedLeaveRightGuide (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*b)) (1:Fin 2) (0:Fin 2)
    let short:=texActualInitialMovingFreshShortAtHighTableMaterial hw ha hA hp loB hiB
    let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let cap:=texActualMovingFreshCapAtShortTableMaterial loB hiB slotLow
    let _ret:=texActualFirstCounterReadyRetTableMaterial (a:=TexActualSuccessShiftA p a) F D hg lane
    let p4:=phaseSpliceTable wall cue (1:Fin 2) (0:Fin 2)
    let p8:=phaseSpliceTable p4 high (3:Fin 4) 0
    let p14:=phaseSpliceTable p8 short (7:Fin 8) 0
    let _p24:=phaseSpliceTable p14 cap (13:Fin 14) 0
    let T:=texActualFirstCounterMovingReadyTableMaterial hN hw ha hA hp loB hiB guide F D hg lane
    let H:=W+Int.ofNat (6*m)
    let pPaid:=(5*m+1)+1+((Bc-1)-H).toNat+1+1
    let e:=((Bc-2)-H).toNat+1+1
    let paid:=pPaid+3*m+(4*m+2+4*m+1)+e
    let pSeed:=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)
    let seed:=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 10 (phaseSpliceOldCfg 6 pSeed))
    let R:=run T seed
    let y:=R paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=27 ∧ y.headA=c.headA ∧ y.headB=H ∧ y.tapeB=overwrite c.tapeB ALo (F.put (c.tapeB ALo) true) ∧
    (∀ i<m,let w:=y.tapeA (c.headA+Int.ofNat i); rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m)) ∧
    (∀ i≤4*m,texEpochSlotOneWindowCap (y.tapeA (c.headA+Int.ofNat i))=decide (i=4*m)) ∧
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (y.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA z)) ∧
    (∀ z,∀ j,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ z,(∀ i≤4*m,z≠c.headA+Int.ofNat i) → y.tapeA z=c.tapeA z) ∧ paid≤(2*n+16)*m ∧
    (∀ i<u,let w:=y.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (y.tapeB (ALo+Int.ofNat i)))=1 := by
  intro wall cue near high short slotLow cap ret p4 p8 p14 p24 T H pPaid e paid pSeed seed R y
  have park:ownsA c.headA:=by simpa using (leaseA 0 (Nat.zero_le _)).1
  obtain ⟨pMeasured,pMode,pA,pB,pTape,pCue,pOff,pOther,pLeft,pRaw,pCap⟩:=
    texActualInitialMovingReadyPrefixMaterial D hg lane guide guideFactor c entry W Bc m n mp np atB layout wallChart rightChart zero
      ownsA ownsB writesB park leaseB grant
  let pOut:=run p8 pSeed pPaid
  let x:=phaseSpliceView (0:Fin 2) pOut
  have xShort(i : Nat)(hi:i<m):let w:=x.tapeB (B0+Int.ofNat i); loB w=decide (i=0)∧hiB w=decide (i+1=m):=by
    dsimp only
    have away:B0+Int.ofNat i≠H:=by
      have capNat:12*m≤(n+2)*m:=Nat.mul_le_mul_right m (by omega)
      have signedCap: Int.ofNat (12*m)≤Int.ofNat ((n+2)*m):=Int.ofNat_le.mpr capNat
      have signedShort: Int.ofNat (m-1)≤Int.ofNat m:=Int.ofNat_le.mpr (Nat.sub_le _ _)
      have sh:=shortHigh
      rw [layout] at sh
      change B0+((m-1:Nat):Int)=W+(((n+2)*m:Nat):Int)-2 at sh
      change ((12*m:Nat):Int)≤(((n+2)*m:Nat):Int) at signedCap
      change ((m-1:Nat):Int)≤(m:Int) at signedShort
      change B0+(i:Int)≠W+((6*m:Nat):Int)
      omega
    rw [show x.tapeB (B0+Int.ofNat i)=c.tapeB (B0+Int.ofNat i) from pOff _ away]
    exact shortChart i hi
  obtain ⟨sMeasured,sMode,sA,sB,sTape,sShort,sNav,sDatum,sOff⟩:=
    texActualInitialMovingFreshShortAtHighMaterial hN hw ha hA hp E loB hiB x rfl B0 Bc m mp pB shortHigh xShort
      ownsA ownsB writesA (fun i hi=>by rw [show x.headA=c.headA from pA]; exact leaseA i (by omega)) shortLease
  let st:=run short (phaseSpliceView (0:Fin 6) pOut) (3*m)
  have sSeed:phaseSpliceOldCfg 4 x=phaseSpliceView (0:Fin 6) pOut:=rfl
  rw [sSeed] at sMeasured sMode sA sB sTape sShort sNav sDatum sOff
  have joinS:=texOriginalMeasuredWriteBankAppend p8 short pSeed pOut (0:Fin 6) st pPaid (3*m)
    (Nat.mul_pos (by decide) mp) ownsA ownsB pMeasured sMeasured
  rw [pMode] at joinS
  let z:=phaseSpliceView (0:Fin 5) (phaseSpliceNewCfg 8 st)
  have zA:z.headA=c.headA:=sA.trans pA
  have zB:z.headB=Bc-2:=sB
  have zTape:z.tapeB=x.tapeB:=sTape
  have zShort(i : Nat)(hi:i<m):let w:=z.tapeB (B0+Int.ofNat i); loB w=decide (i=0)∧hiB w=decide (i+1=m):=by dsimp only; rw [zTape]; exact xShort i hi
  have zSlot(i : Nat)(hi:i≤4*m):slotLow (z.tapeA (z.headA+Int.ofNat i))=decide (i=0):=by
    rw [zA]
    change rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (st.tapeA (c.headA+Int.ofNat i))))=_
    rw [sNav]
    have xTapeA:x.tapeA=c.tapeA:=pTape
    rw [xTapeA]
    exact slotChart i hi
  obtain ⟨cMeasured,cMode,cA,cB,cTape,cMark,cOld,cOff⟩:=
    texActualMovingFreshCapFromShortHighMaterial loB hiB slotLow (fun u v held=>by unfold slotLow texActualMovingStageNavReadMaterial; rw [held])
      z rfl Bc B0 m mp zB shortHigh zShort zSlot ownsA ownsB writesA (by rw [zA]; exact leaseA) shortLease
  let cp:=run cap (phaseSpliceView (0:Fin 10) (phaseSpliceNewCfg 8 st)) (4*m+2+4*m+1)
  have cSeed:phaseSpliceOldCfg 2 (phaseSpliceOldCfg 3 z)=phaseSpliceView (0:Fin 10) (phaseSpliceNewCfg 8 st):=rfl
  rw [cSeed] at cMeasured cMode cA cB cTape cMark cOld cOff
  have joinC:=texOriginalMeasuredWriteBankAppend p14 cap (phaseSpliceOldCfg 6 pSeed) (phaseSpliceNewCfg 8 st)
    (0:Fin 10) cp (pPaid+3*m) (4*m+2+4*m+1) (by omega) ownsA ownsB joinS cMeasured
  rw [show (phaseSpliceNewCfg 8 st).state=13 from congrArg (phaseSpliceNewMode 8) sMode] at joinC
  let q:=phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 14 cp)
  have qA:q.headA=c.headA:=cA.trans zA
  have qB:q.headB=Bc-2:=cB
  have qTape:q.tapeB=pOut.tapeB:=cTape.trans zTape
  have widthEq:(n+2)*m=6*m+((n-6+2)*m):=by
    rw [←Nat.add_mul,show 6+(n-6+2)=n+2 by omega]
  have relative:Bc=H+Int.ofNat ((n-6+2)*m):=by
    change Bc=W+Int.ofNat (6*m)+Int.ofNat ((n-6+2)*m)
    calc
      Bc = W+Int.ofNat ((n+2)*m) := layout
      _ = W+Int.ofNat (6*m+((n-6+2)*m)) := congrArg (fun v:Nat=>W+Int.ofNat v) widthEq
      _ = _ := by
        rw [show Int.ofNat (6*m+((n-6+2)*m))=Int.ofNat (6*m)+Int.ofNat ((n-6+2)*m) from (Int.ofNat_add_ofNat (6*m) ((n-6+2)*m)).symm,Int.add_assoc]
  have Hle:H≤Bc-2:=by
    rw [relative]
    have capNat:2≤(n-6+2)*m:=by
      have h:2≤n-6+2:=by omega
      have big:n-6+2≤(n-6+2)*m:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n-6+2) mp
      exact h.trans big
    have capInt:(2:Int)≤Int.ofNat ((n-6+2)*m):=Int.ofNat_le.mpr capNat
    omega
  have cLe:c.headB≤H:=by
    rw [atB]
    exact Int.add_le_add_left (Int.ofNat_le.mpr (by omega : m≤6*m)) W
  let rSeed:=phaseSpliceView (0:Fin 4) (phaseSpliceNewCfg 14 cp)
  have rHigh:rSeed.headB=ALo+Int.ofNat (u-1):=qB.trans arithHigh.symm
  have rPose:rSeed.headA=c.headA:=qA
  have rChart : ∀ i<u,let w:=rSeed.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u):=by
    intro i hi
    dsimp only
    have away:ALo+Int.ofNat i≠H:=ne_of_gt (lowAway.trans_le (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le i))))
    have held:rSeed.tapeB (ALo+Int.ofNat i)=c.tapeB (ALo+Int.ofNat i):=by
      change q.tapeB (ALo+Int.ofNat i)=_
      rw [qTape]
      exact pOff _ away
    rw [held]
    exact arithChart i hi
  have rCounter : texSlotCounterValue u (fun i=>F.digit (rSeed.tapeB (ALo+Int.ofNat i)))=0:=by
    rw [←counterZero]
    apply texSlotCounterValueCongr
    intro i _hi
    have away:ALo+Int.ofNat i≠H:=ne_of_gt (lowAway.trans_le (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le i))))
    change F.digit (q.tapeB (ALo+Int.ofNat i))=_
    rw [qTape,pOff _ away]
  have rCue : ∀ z,H≤z → z≤rSeed.headB →
      texEpochLaneGuideRead D hg (rSeed.tapeB z) lane.castSucc=decide (z=H):=by
    intro z lo hi
    change texEpochLaneGuideRead D hg (q.tapeB z) lane.castSucc=_
    rw [qTape]
    exact pCue z lo (by change z≤q.headB at hi; rwa [qB] at hi)
  have rLease : ∀ z,H≤z → z≤rSeed.headB → ownsB z:=by
    intro z lo hi
    change z≤q.headB at hi
    rw [qB] at hi
    exact leaseB z (cLe.trans lo) (by omega)
  have rPaid : (rSeed.headB-H).toNat+1+1=e:=by
    change (q.headB-H).toNat+1+1=e
    rw [qB]
  obtain ⟨measuredR,rMode,rA,rB,rTape,rWritten,rMarks,rValue,_,_⟩:=
    texActualFirstCounterReadyRetMeasuredMaterial F D hg lane rSeed rfl ALo H u up lowAway rHigh rChart rCounter rCue
      ownsA ownsB writesB (rPose.symm ▸ park) rLease lowGrant grant
  rw [rPaid] at measuredR rMode rA rB rTape rWritten rMarks rValue
  let out:=run ret rSeed e
  have outTape:out.tapeA=cp.tapeA:=rTape
  have rCap:e≤(n-6+2)*m:=by
    have bound : ((Bc-2)-H).toNat≤(n-6+2)*m-2:=by
      apply Int.toNat_le.mpr
      rw [relative]
      have wide:2≤(n-6+2)*m:=by
        have h:2≤n-6+2:=by omega
        have big:n-6+2≤(n-6+2)*m:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n-6+2) mp
        exact h.trans big
      have cast:Int.ofNat ((n-6+2)*m-2)=Int.ofNat ((n-6+2)*m)-2:=Int.ofNat_sub wide
      change H+Int.ofNat ((n-6+2)*m)-2-H≤Int.ofNat ((n-6+2)*m-2)
      rw [cast]
      omega
    dsimp [e]
    have wide:2≤(n-6+2)*m:=by
      have h:2≤n-6+2:=by omega
      have big:n-6+2≤(n-6+2)*m:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n-6+2) mp
      exact h.trans big
    omega
  have capOld (v:Int):stationarySlotOld (by decide : 0<2) (cp.tapeA v)=stationarySlotOld (by decide : 0<2) (st.tapeA v):=cOld v
  have full:=texOriginalMeasuredWriteBankAppend p24 ret (phaseSpliceOldCfg 10 (phaseSpliceOldCfg 6 pSeed))
    (phaseSpliceNewCfg 14 cp) (0:Fin 4) out (pPaid+3*m+(4*m+2+4*m+1)) e (by dsimp [e]; omega) ownsA ownsB joinC measuredR
  rw [show (phaseSpliceNewCfg 14 cp).state=23 from congrArg (phaseSpliceNewMode 14) cMode] at full
  have result:y=phaseSpliceNewCfg 24 out:=full.atStop
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [result]; exact full
  · rw [result]; exact congrArg (phaseSpliceNewMode 24) rMode
  · rw [result]; exact rA.trans rPose
  · rw [result]; exact rB
  · rw [result]
    change out.tapeB=_
    have base:rSeed.tapeB=pOut.tapeB:=qTape
    have ne:ALo≠H:=by change H<ALo at lowAway; omega
    have rawLow:rSeed.tapeB ALo=c.tapeB ALo:=by rw [base]; exact pOff _ ne
    have header:rSeed.tapeB H=pOut.tapeB H:=congrFun base H
    have atH : texEpochLaneGuidePut D hg (rSeed.tapeB H) lane.castSucc false=c.tapeB H:=by
      have fields:=texEpochLaneGuidePutFields D hg (rSeed.tapeB H) lane.castSucc false
      apply texOriginalActualGuideWordExt D hg
      · exact fields.2.2.1.trans (by rw [header]; exact pLeft _)
      · intro j
        by_cases eq:j=lane.castSucc
        · subst j
          exact fields.1.trans (zero _ le_rfl Hle).symm
        · exact (fields.2.1 j eq).trans (by rw [header]; exact pOther _ _ eq)
      · exact fields.2.2.2.trans (by rw [header]; exact pRaw _)
    rw [rWritten]
    have changedH:overwrite rSeed.tapeB ALo (F.put (rSeed.tapeB ALo) true) H=rSeed.tapeB H:=by simp [overwrite,Ne.symm ne]
    rw [changedH,atH,rawLow]
    funext v
    by_cases vH:v=H
    · subst v
      simp [overwrite,Ne.symm ne]
    · by_cases vLow:v=ALo
      · subst v
        simp [overwrite,ne]
      · have held:rSeed.tapeB v=c.tapeB v:=by rw [base]; exact pOff _ vH
        simp [overwrite,vH,vLow,held]
  · intro i hi
    rw [result]
    change (let w:=out.tapeA (c.headA+Int.ofNat i); rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0) ∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m))
    rw [outTape]
    dsimp only
    unfold texActualDetectorFixedShortRead
    rw [capOld]
    have xHead:x.headA=c.headA:=pA
    rw [←xHead]
    exact sShort i hi
  · intro i hi
    rw [result]
    change texEpochSlotOneWindowCap (out.tapeA (c.headA+Int.ofNat i))=_
    rw [outTape,←zA]
    exact cMark i hi
  · intro v
    rw [result]
    change texActualMovingStageNavReadMaterial hN hw ha hA hp (out.tapeA v)=_
    rw [outTape]
    unfold texActualMovingStageNavReadMaterial
    rw [capOld]
    exact (sNav v).trans (congrArg (texActualMovingStageNavReadMaterial hN hw ha hA hp) (congrFun pTape v))
  · intro v j
    rw [result]
    change texEpochIncomingSlotDatum hp E (out.tapeA v) j=_
    rw [outTape]
    exact (texOriginalActualStageDatumFromOldA hp E j _ _ (capOld v)).trans ((sDatum v j).trans (congrArg (fun w=>texEpochIncomingSlotDatum hp E w j) (congrFun pTape v)))
  · intro v away
    rw [result]
    change out.tapeA v=c.tapeA v
    rw [outTape]
    have hold:cp.tapeA v=st.tapeA v:=by
      by_contra ne
      obtain ⟨i,hi,eq⟩:=cOff v ne
      exact away i hi (by rw [←zA]; exact eq)
    rw [hold]
    have xHead:x.headA=c.headA:=pA
    exact (sOff v (fun i hi eq=>away i (by omega) (by rw [←xHead]; exact eq))).trans (congrFun pTape v)
  · exact texActualFirstMovingReadyClockCapMaterial n m pPaid e np mp pCap rCap

  · rw [result]; exact rMarks
  · rw [result]; exact rValue

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact selected corrected ready28 on the actual attained A2
configuration. Every needed chart is derived by the preceding
real mounted preparation, every lease from parent I1. This is
the distinct selected static prep factory and true local run,
not a postulated later global endpoint. -/
theorem texActualSelectedFirstCounterMovingReadyAtReachedMaterial {q p a b r k g : Nat}
    (hk : 0<k) (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<r) (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g)
    (x : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (s K : Nat) (positive : 0<s) (Kroom : 8≤K) (A1 Bp : Int)
    (ownsA ownsB writesA writesB : Int→Prop) :
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let Dp:=Bp+Int.ofNat s
    let W:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+(k+10+2)*m)
    let B0:=Dp+Int.ofNat (4*L+1+((k+10+1)*m-1))
    let ALo:=Bc-2-Int.ofNat (u-1)
    let A2:=A1+Int.ofNat (K*m)
    let H:=W+Int.ofNat (6*m)
    let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let loB:=fun w=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) w)))
    let hiB:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) w)))
    let guide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    x.headA=A2 → x.headB=W+Int.ofNat m →
    (∀ i<m,let w:=x.tapeB (B0+Int.ofNat i);loB w=decide (i=0)∧hiB w=decide (i+1=m)) →
    (∀ i≤4*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA (A2+Int.ofNat i))))=decide (i=0)) →
    (∀ z,W+Int.ofNat m≤z → z≤H → texEpochLaneGuideRead D hg (x.tapeB z) (Fin.last k)=decide (z=H)) →
    (∀ z,H≤z → z≤Bc-1 → guide (x.tapeB z)=decide (z=Bc-1)) →
    (∀ l : Fin k,∀ z,H≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (x.tapeB z) l.castSucc=false) →
    (∀ i<u,let w:=x.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) →
    texSlotCounterValue u (fun i=>F.digit (x.tapeB (ALo+Int.ofNat i)))=0 →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk hN hw ha hA h0 hc hb hp hB hd hh hr hg D E filler
    let seed:=phaseSpliceView (0:Fin 28) x
    let pPaid:=(5*m+1)+1+((Bc-1)-H).toNat+1+1
    let e:=((Bc-2)-H).toNat+1+1
    let paid:=pPaid+3*m+(4*m+2+4*m+1)+e
    let y:=run prep.ready seed paid
    TexOriginalMeasuredWriteBank prep.ready seed paid y ownsA ownsB ∧ y.state=27 ∧ y.headA=A2 ∧ y.headB=H ∧
    y.tapeB=overwrite x.tapeB ALo (F.put (x.tapeB ALo) true) ∧
    (∀ i<m,let w:=y.tapeA (A2+Int.ofNat i);rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m)) ∧
    (∀ i≤4*m,texEpochSlotOneWindowCap (y.tapeA (A2+Int.ofNat i))=decide (i=4*m)) ∧
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (y.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA z)) ∧
    (∀ z,∀ j,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (x.tapeA z) j) ∧
    (∀ z,(∀ i≤4*m,z≠A2+Int.ofNat i) → y.tapeA z=x.tapeA z) ∧ paid≤(2*(k+10)+16)*m ∧
    (∀ i<u,let w:=y.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (y.tapeB (ALo+Int.ofNat i)))=1 :=by
  intro L m u Dp W Bc B0 ALo A2 H F loB hiB guide atA atB short slots wall right zero arith counter aRect bRect prep seed pPaid e paid y
  obtain ⟨mp,layout,shortHigh,leaseA,shortLease,leaseB,grant⟩:=
    texActualEnlargedFirstMovingReadyGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  obtain ⟨up,apart,arithHigh,_⟩:=texActualEnlargedFirstMovingCounterCoordinatesMaterial s (k+10) positive (by omega) Bp
  have lowGrant:=texActualEnlargedFirstMovingCounterWriteGrantMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  let c:=phaseSpliceView (0:Fin 2) x
  let lane:Fin k:=⟨0,hk⟩
  have factor : ∀ v w,stationarySlotOld (texEpochRecordGuidePos hg) v=stationarySlotOld (texEpochRecordGuidePos hg) w→guide v=guide w:=
    (texActualConcreteMovingSuccessCounterFactorsMaterial h0 hc hb hp hB hd hr hg).2.2.2.2
  have cPose:c.headA=A2:=atA
  have cHeadB:c.headB=W+Int.ofNat m:=atB
  have slotChart : ∀ i≤4*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (c.tapeA (c.headA+Int.ofNat i))))=decide (i=0):=by rw [cPose]; exact slots
  have wallChart : ∀ z,c.headB≤z → z≤H → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=H):=by rw [cHeadB]; exact wall
  have native:=texActualFirstCounterMovingReadyMeasuredMaterial hN hw ha hA hp E loB hiB guide F D hg lane factor c rfl W B0 Bc ALo m (k+10) u
    mp (by omega) up apart arithHigh arith counter cHeadB layout shortHigh short slotChart wallChart right (zero lane)
    ownsA ownsB writesA writesB (by rw [cPose]; exact leaseA) shortLease (by rw [cHeadB]; exact leaseB) grant lowGrant
  obtain ⟨measured,mode,aa,bb,heldB,shortA,capA,nav,datum,exterior,bill,marks,value⟩:=native
  have yA:y.headA=A2:=aa.trans cPose
  refine ⟨measured,mode,yA,bb,heldB,?_,?_,nav,datum,?_,bill,marks,value⟩
  · rw [←cPose]; exact shortA
  · rw [←cPose]; exact capA
  · rw [←cPose]; exact exterior

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Genuine local first moving ready followed by actual decision on
its unique measured endpoint. Counter1 and guide custody derive from
the same paid first-only row, and both local banks are from one
compiled selected factory. No supplied future decision chart. -/
theorem texActualSelectedFirstCounterReadyThenDecisionAtReachedMaterial {q p a b r k g : Nat}
    (hk : 0<k) (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<r) (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g)
    (x : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (s K : Nat) (positive : 0<s) (Kroom : 8≤K) (A1 Bp : Int)
    (ownsA ownsB writesA writesB : Int→Prop) :
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let Dp:=Bp+Int.ofNat s
    let W:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+(k+10+2)*m)
    let B0:=Dp+Int.ofNat (4*L+1+((k+10+1)*m-1))
    let ALo:=Bc-2-Int.ofNat (u-1)
    let A2:=A1+Int.ofNat (K*m)
    let H:=W+Int.ofNat (6*m)
    let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let loB:=fun w=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) w)))
    let hiB:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) w)))
    let guide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    x.headA=A2 → x.headB=W+Int.ofNat m →
    (∀ i<m,let w:=x.tapeB (B0+Int.ofNat i);loB w=decide (i=0)∧hiB w=decide (i+1=m)) →
    (∀ i≤4*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA (A2+Int.ofNat i))))=decide (i=0)) →
    (∀ z,W+Int.ofNat m≤z → z≤H → texEpochLaneGuideRead D hg (x.tapeB z) (Fin.last k)=decide (z=H)) →
    (∀ z,H≤z → z≤Bc-1 → guide (x.tapeB z)=decide (z=Bc-1)) →
    (∀ l : Fin k,∀ z,H≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (x.tapeB z) l.castSucc=false) →
    (∀ i<u,let w:=x.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) →
    texSlotCounterValue u (fun i=>F.digit (x.tapeB (ALo+Int.ofNat i)))=0 →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk hN hw ha hA h0 hc hb hp hB hd hh hr hg D E filler
    let seed:=phaseSpliceView (0:Fin 28) x
    let pPaid:=(5*m+1)+1+((Bc-1)-H).toNat+1+1
    let e:=((Bc-2)-H).toNat+1+1
    let paid:=pPaid+3*m+(4*m+2+4*m+1)+e
    let y:=run prep.ready seed paid
    TexOriginalMeasuredWriteBank prep.ready seed paid y ownsA ownsB ∧ y.state=27 ∧ y.headA=A2 ∧ y.headB=H ∧
    y.tapeB=overwrite x.tapeB ALo (F.put (x.tapeB ALo) true) ∧
    (∀ i<m,let w:=y.tapeA (A2+Int.ofNat i);rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m)) ∧
    (∀ i≤4*m,texEpochSlotOneWindowCap (y.tapeA (A2+Int.ofNat i))=decide (i=4*m)) ∧
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (y.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA z)) ∧
    (∀ z,∀ j,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (x.tapeA z) j) ∧
    (∀ z,(∀ i≤4*m,z≠A2+Int.ofNat i) → y.tapeA z=x.tapeA z) ∧ paid≤(2*(k+10)+16)*m ∧
    (∀ i<u,let w:=y.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (y.tapeB (ALo+Int.ofNat i)))=1 ∧
    let decisionSeed:=phaseSpliceView (0:Fin 20) y
    let d:=((Bc-1)-H).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u
    let decisionPaid:=1+d+e
    let z:=run prep.decision decisionSeed decisionPaid
    (∀ t<decisionPaid,(run prep.decision decisionSeed t).state≠(15:Fin 20)∧(run prep.decision decisionSeed t).state≠(19:Fin 20)) ∧
    z.state=(if 1+1=2^u then (19:Fin 20) else 15) ∧ z.headA=A2 ∧ z.headB=H ∧
    z.tapeA=y.tapeA ∧ z.tapeB=y.tapeB ∧
    (∀ t≤decisionPaid,ownsA (run prep.decision decisionSeed t).headA∧ownsB (run prep.decision decisionSeed t).headB) ∧
    1<2^u ∧ decisionPaid≤(2*(k+10)+3)*m :=by
  intro L m u Dp W Bc B0 ALo A2 H F loB hiB guide atA atB short slots wall right zero arith counter aRect bRect prep seed pPaid e paid y
  obtain ⟨measured,mode,aa,bb,heldB,shortA,capA,nav,datum,exterior,bill,marks,value⟩:=
    texActualSelectedFirstCounterMovingReadyAtReachedMaterial hk hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler
      x s K positive Kroom A1 Bp ownsA ownsB writesA writesB atA atB short slots wall right zero arith counter aRect bRect
  have decision:=texActualSelectedFirstMovingDecisionAtReachedMaterial hk hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler
    y x.tapeB s K positive Kroom A1 Bp ownsA ownsB writesA writesB aa bb heldB right zero marks value aRect bRect
  exact ⟨measured,mode,aa,bb,heldB,shortA,capA,nav,datum,exterior,bill,marks,value,decision⟩

end TwoTapes.Physical.Preparation
