module
public import WindowTexActualInitialMovingReadyPrefixMaterial
public import WindowTexActualInitialMovingFreshShortAtHighMaterial
public import WindowTexActualMovingFreshCapFromShortHighMaterial
public import WindowTexOriginalActualActiveStageRewindsAndConsumesNear
public import WindowTexOriginalActualCounterReturnBoth
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual first moving ready28 from the genuine A2/W+m
initial-preparation endpoint. New physical short and cap are
authored without touching assigned prefixes, and both heads
reach the actual W-high after the selected cue is erased. -/
theorem texActualInitialMovingReadyMaterial {p a b r k g : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (E : Fin p≃TexOriginalLogicalRecord k g)
    (loB hiB guide : Fin (TexEpochRecordGuideSize r*b) → Bool)
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (guideFactor : ∀ x y,stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y → guide x=guide y)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (W B0 Bc : Int) (m n : Nat) (mp : 0<m) (np : 10≤n)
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
    (grant : writesB (W+Int.ofNat (6*m))) :
    let wall:=texOriginalActualShiftChildRightSeek (a:=TexActualSuccessShiftA p a) (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
    let cue:=texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane true
    let near:=texOriginalRetainedSeekParentRight (a:=TexActualSuccessShiftA p a) guide
    let high:=phaseSpliceTable near (texOriginalRetainedLeaveRightGuide (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*b)) (1:Fin 2) (0:Fin 2)
    let short:=texActualInitialMovingFreshShortAtHighTableMaterial hw ha hA hp loB hiB
    let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let cap:=texActualMovingFreshCapAtShortTableMaterial loB hiB slotLow
    let mark:=fun (w:Fin (TexEpochRecordGuideSize r*b))=>texEpochLaneGuideRead D hg w lane.castSucc
    let _ret:=phaseSpliceTable (taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) mark)
      (texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane false) (1:Fin 2) (0:Fin 2)
    let p4:=phaseSpliceTable wall cue (1:Fin 2) (0:Fin 2)
    let p8:=phaseSpliceTable p4 high (3:Fin 4) 0
    let p14:=phaseSpliceTable p8 short (7:Fin 8) 0
    let _p24:=phaseSpliceTable p14 cap (13:Fin 14) 0
    let T:=texActualInitialMovingReadyTableMaterial hN hw ha hA hp loB hiB guide D hg lane
    let H:=W+Int.ofNat (6*m)
    let pPaid:=(5*m+1)+1+((Bc-1)-H).toNat+1+1
    let e:=((Bc-2)-H).toNat+1+1
    let paid:=pPaid+3*m+(4*m+2+4*m+1)+e
    let pSeed:=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)
    let seed:=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 10 (phaseSpliceOldCfg 6 pSeed))
    let R:=run T seed
    let y:=R paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=27 ∧ y.headA=c.headA ∧ y.headB=H ∧ y.tapeB=c.tapeB ∧
    (∀ i<m,let w:=y.tapeA (c.headA+Int.ofNat i); rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m)) ∧
    (∀ i≤4*m,texEpochSlotOneWindowCap (y.tapeA (c.headA+Int.ofNat i))=decide (i=4*m)) ∧
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (y.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA z)) ∧
    (∀ z,∀ j,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ z,(∀ i≤4*m,z≠c.headA+Int.ofNat i) → y.tapeA z=c.tapeA z) ∧ paid≤(2*n+16)*m := by
  intro wall cue near high short slotLow cap mark ret p4 p8 p14 p24 T H pPaid e paid pSeed seed R y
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
  have hZero:H+Int.ofNat 0=H:=Int.add_zero _
  have retChart : ∀ v,H+Int.ofNat 0≤v → v≤q.headB →
      texEpochLaneGuideRead D hg (q.tapeB v) lane.castSucc=decide (v=H+Int.ofNat 0):=by
    intro v lo hi
    rw [qTape,hZero]
    exact pCue v (by rw [hZero] at lo; exact lo) (by rw [qB] at hi; exact hi)
  have retLease:∀ v,H+Int.ofNat 0≤v → v≤q.headB → ownsB v:=by
    intro v lo hi
    rw [hZero] at lo
    rw [qB] at hi
    exact leaseB v (cLe.trans lo) (by omega)
  obtain ⟨rEarly,rMode,rA,rB,rTape,rZero,rOff,rOther,rLeft,rRaw,rVisit,rCap⟩:=
    texOriginalActualShiftReturnsToRetainedCue D hg lane q rfl H Bc (n-6) m 0 mp (Nat.zero_le _) (by omega) relative qB
      retChart ownsA ownsB writesB (qA.symm ▸ park) retLease (hZero.symm ▸ grant)
  simp only [qB,hZero] at rEarly rMode rA rB rTape rZero rOff rOther rLeft rRaw rVisit rCap
  let out:=run ret (phaseSpliceView (0:Fin 4) (phaseSpliceNewCfg 14 cp)) e
  have outMode:out.state=3:=rMode
  have outTape:out.tapeA=cp.tapeA:=rTape
  have capOld (v:Int):stationarySlotOld (by decide : 0<2) (cp.tapeA v)=stationarySlotOld (by decide : 0<2) (st.tapeA v):=cOld v
  have measuredR:TexOriginalMeasuredWriteBank ret (phaseSpliceView (0:Fin 4) (phaseSpliceNewCfg 14 cp)) e out ownsA ownsB:=
    ⟨by rw [outMode]; exact rEarly,rfl,rVisit⟩
  have full:=texOriginalMeasuredWriteBankAppend p24 ret (phaseSpliceOldCfg 10 (phaseSpliceOldCfg 6 pSeed))
    (phaseSpliceNewCfg 14 cp) (0:Fin 4) out (pPaid+3*m+(4*m+2+4*m+1)) e (by dsimp [e]; omega) ownsA ownsB joinC measuredR
  rw [show (phaseSpliceNewCfg 14 cp).state=23 from congrArg (phaseSpliceNewMode 14) cMode] at full
  have result:y=phaseSpliceNewCfg 24 out:=full.atStop
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [result]; exact full
  · rw [result]; exact congrArg (phaseSpliceNewMode 24) rMode
  · rw [result]; exact rA.trans qA
  · rw [result]; exact rB
  · rw [result]
    funext v
    by_cases atH:v=H
    · subst v
      apply texOriginalActualGuideWordExt D hg
      · exact (rLeft _).trans (by rw [qTape]; exact pLeft _)
      · intro j
        by_cases same:j=lane.castSucc
        · subst j; exact (rZero _ le_rfl Hle).trans (zero _ le_rfl Hle).symm
        · exact (rOther _ _ same).trans (by rw [qTape]; exact pOther _ _ same)
      · exact (rRaw _).trans (by rw [qTape]; exact pRaw _)
    · exact (rOff v atH).trans (by rw [qTape]; exact pOff v atH)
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
  · dsimp [paid]
    have eCap:(n-6+2)*m=(n-4)*m:=by congr 1; omega
    rw [eCap] at rCap
    rw [show (2*n+16)*m=(n+6)*m+(n-4)*m+14*m by
      have e:n+6+(n-4)+14=2*n+16:=by omega
      rw [←Nat.add_mul,←Nat.add_mul,e]]
    omega

end TwoTapes.Physical.Preparation
