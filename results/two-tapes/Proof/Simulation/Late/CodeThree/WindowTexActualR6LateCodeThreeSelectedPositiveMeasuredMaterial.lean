module
public import WindowTexActualLateCodeThreeSelectedPositivePrepareReadbackMaterial
public import WindowTexActualLateCodeThreeSelectedWriterMeasuredMaterial
public import WindowTexActualR6LateCodeThreePositiveCompleteMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Concrete selected four-piece code3 from true returned-slot
painted fields and actual B header/mark/leases. All local runs
are caused by the attained prior endpoint. Same fixed S complete
paid quiet chronology, literal writer output at Aj,D. -/
theorem texActualR6LateCodeThreeSelectedPositiveMeasuredMaterial {q Q p a b r g raw:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (E:Fin p≃TexOriginalLogicalRecord W.lanes g) (filler:Fin p)
    (F:TexSlotCounterLens (r*TexOriginalSharedFrameB p b) raw)
    (shortLoB shortHiB:Fin raw→Bool) (oldHome:Fin (UnitRulerB b)→Bool)
    (c:Configuration 2 (TexActualSuccessShiftA p a) (r*TexOriginalSharedFrameB p b)) (entry:c.state=0)
    (Bp Bc B0:Int) (K m s:Nat) (room:8≤K) (mp:0<m) (sp:0<s) (e:Nat) (ep:0<e)
    (scale:m=2^e) (atB:c.headB=Bc) (align:B0+Int.ofNat (m-1)=Bc-2)
    (wholeLo:∀ i<K*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
       (c.tapeA (c.headA+Int.ofNat i))))=decide (i=0))
    (shortLo:∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA
       (c.tapeA (c.headA+Int.ofNat i)))=decide (i=0))
    (shortHi:∀ i<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
       (c.tapeA (c.headA+Int.ofNat i)))=decide (i+1=m))
    (wholeHi:∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
       (c.tapeA (c.headA+Int.ofNat i))))=decide (i+1=K*m))
    (shortChart:∀ i<m,let w:=c.tapeB (B0+Int.ofNat i);
      shortLoB (F.oldWord w)=decide (i=0) ∧ shortHiB (F.oldWord w)=decide (i+1=m))
    (childHeader:∀ i<e,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bc+Int.ofNat i))))=decide (i+1=e))
    (childChart:∀ i<e,(texChildHeaderPackedWriter hd).first (unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bc+Int.ofNat i))))=decide (i=0))
    (parentSpan:Bp≤Bc-2)
    (homeChart:∀ z,Bp≤z → z≤Bc-2 → oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (c.tapeB z)))))=decide (z=Bp))
    (parentChart:∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i))))=decide (i+1=s))
    (ownsA ownsB grant:Int→Prop)
    (leaseA:∀ z,c.headA≤z → z≤c.headA+Int.ofNat (4*m) → ownsA z)
    (recordGrant:∀ i≤4*m,ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i))
    (cross:∀ i≤2,ownsB (Bc-2+Int.ofNat i))
    (childLease:∀ i≤e,ownsB (Bc+Int.ofNat i))
    (recordLease:∀ i≤4*m,ownsB ((Bc+Int.ofNat e)+Int.ofNat i))
    (opcodeLease:ownsB (Bc-1))
    (parentLease:∀ z,Bp≤z → z≤Bc-2 → ownsB z) (parentRead:∀ i≤s,ownsB (Bp+Int.ofNat i))
    (lease:∀ i<K*m,ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i))
    (park:ownsB c.headB) (back:∀ i≤2,ownsB (Bc-Int.ofNat i))
    (shortLease:∀ i<m,ownsB (B0+Int.ofNat i))
    (L:Nat) (center:Fin W.lanes→Nat) (left:∀ j,2*m≤center j) (right:∀ j,center j+2*m≤4*L)
    (marked:∀ j i,i≤4*L→(texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))) j).2=decide (i=center j))
    (writerHome:∀ i≤s+4*L,oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i)))))))=decide (i=0))
    (writerLease:∀ i≤s+4*L,ownsB (Bp+Int.ofNat i))
    (writeStationary:∀ j i,i<4*m+1→grant (Bp+Int.ofNat s+Int.ofNat (center j-2*m+i)))
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (r*TexOriginalSharedFrameB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (r*TexOriginalSharedFrameB p b))
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (S:Table Q (TexActualSuccessShiftA p a) (r*TexOriginalSharedFrameB p b)) (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial q W 1 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
      let cm:=texActualR6CoreModeMaterial q W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C rest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) :
    let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
    let V:=texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp
    let prepSeed:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c))
    let prepPaid:=(K*m+K*m+2)+(4*m+2)
    let p:=run C.prepared prepSeed prepPaid
    let readBase:=phaseSpliceView (0:Fin 2) p
    let readSeed:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 3 readBase)))
    let readPaid:=((((4*m+1)+2)+e)+(4*m+1))+(((4*m+1)+(e+1))+1+((Bc-2-Bp).toNat+1+s))
    let y:=run C.positive readSeed readPaid
    let datum:=fun i=>stationaryTaggedSlotData hp
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr
        (c.tapeB ((Bc+Int.ofNat e)+Int.ofNat i))))))
    let writerBase:=phaseSpliceView (5:Fin 6) y
    let _writerSeed:=texOriginalFailedDirectSerialCfg (⟨0,hk⟩:Fin W.lanes) (texOriginalDirectSuffixSourceCfg writerBase)
    let n:=4*m+1
    let bill:=fun j:Fin W.lanes=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let writerPaid:=(List.ofFn bill).sum
    let prepOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 1 0
      (texActualR6LateCodeThreePrepareRoomMaterial W) (texActualR6LateCodeThreePrepareExitMaterial q W) i)
    let seed:=texActualMovingRetagCfgMaterial prepOut prepSeed
    let total:=prepPaid+1+(readPaid+writerPaid)
    let out:=run S seed total
    let addr:=fun (j:Fin W.lanes) i=>Bp+Int.ofNat s+Int.ofNat (center j-2*m+i)
    let word:=fun w=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w)
    out.state=lift (texActualR6FailedSuffixLateBranchModeMaterial q W) ∧
    out.headA=c.headA ∧ out.headB=Bp+Int.ofNat s ∧ out.tapeA=y.tapeA ∧
    (∀ z,stationaryTaggedSlotOld hp (V (out.tapeA z))=stationaryTaggedSlotOld hp (V (c.tapeA z))) ∧
    (∀ i<n,stationarySlotPayload (by decide:0<2) (out.tapeA (c.headA+Int.ofNat i))=
      if i+1=n then (1:Fin 2) else 0) ∧
    (∀ j i,i<n→word (out.tapeB (addr j i)) j=E (datum i) j) ∧
    (∀ j z,(∀ i<n,z≠addr j i)→word (out.tapeB z) j=word (c.tapeB z) j) ∧
    (∀ i<s,out.tapeB (Bp+Int.ofNat i)=c.tapeB (Bp+Int.ofNat i)) ∧
    (∀ z,stationarySlotPayload gr (out.tapeB z)=stationarySlotPayload gr (c.tapeB z)) ∧
    (∀ t<total,(run S seed t).state≠zero) ∧
    ∀ t≤total,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB := by
  intro C V prepSeed prepPaid p readBase readSeed readPaid y datum writerBase writerSeed n bill writerPaid prepOut seed total out addr word
  obtain ⟨prepEarly,prepHit,pB,pTape,prepVisits,readEarly,readHit,yA,yB,yTape,yKept,yEnds,yData,readVisits⟩:=
    texActualLateCodeThreeSelectedPositivePrepareReadbackMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
      c entry Bp Bc B0 K m s room mp sp e ep atB align wholeLo shortLo shortHi wholeHi shortChart
      childHeader childChart parentSpan homeChart parentChart ownsA ownsB grant leaseA recordGrant cross
      childLease recordLease opcodeLease parentLease parentRead lease park back shortLease
  have writerB:writerBase.tapeB=c.tapeB:=yTape
  have writerPose:writerBase.headB=Bp+Int.ofNat s:=yB
  have marks0 (j:Fin W.lanes) (i:Nat) (hi:i≤4*L):(word (writerBase.tapeB (writerBase.headB+Int.ofNat i)) j).2=decide (i=center j) := by
    rw [writerB,writerPose]
    exact marked j i hi
  have home0 (i:Nat) (hi:i≤s+4*L):oldHome (stationaryTaggedSlotOld hp
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr (writerBase.tapeB (Bp+Int.ofNat i)))))))=decide (i=0) := by
    rw [writerB]
    exact writerHome i hi
  have header0 (i:Nat) (hi:i<s):(texChildHeaderPackedWriter hd).last (unitRulerOld hr
      (stationarySlotOld gr (writerBase.tapeB (Bp+Int.ofNat i))))=decide (i+1=s) := by
    rw [writerB]
    exact parentChart i hi
  have write0 (j:Fin W.lanes) (i:Nat) (hi:i<n):grant (writerBase.headB+Int.ofNat (center j-2*m+i)) := by
    rw [writerPose]
    exact writeStationary j i hi
  obtain ⟨writeEarlyV,writeHitV,wA,wB,wTape,wData,wOther,wHdr,wGuide,writeVisits⟩:=
    texActualLateCodeThreeSelectedWriterMeasuredMaterial hN hw ha hA hp hd hh hr gr E hk filler F shortLoB shortHiB oldHome
      c writerBase c.headA Bp K m L s room mp sp rfl yA writerPose center left right wholeLo shortLo shortHi yKept yEnds
      marks0 home0 header0 ownsA ownsB grant (fun i hi=>recordGrant i (by omega)) writerLease write0
  have writeEarly (t:Nat) (ht:t<writerPaid):(run C.writer writerSeed t).state≠Fin.last (11*W.lanes) := by
    intro eq
    exact writeEarlyV t ht (congrArg Fin.val eq)
  have writeHit:(run C.writer writerSeed writerPaid).state=Fin.last (11*W.lanes) := Fin.ext writeHitV
  have choiceRows:C.choose=texOriginalLateDirectZeroChoice (fun w=>shortLoB (F.oldWord w)) :=
    (texActualLateCodeThreeSelectedReceiptTablesMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome).1
  obtain ⟨exactOut,mode,quiet,visits⟩:=
    texActualR6LateCodeThreePositiveCompleteMaterial W hk C (fun w=>shortLoB (F.oldWord w)) choiceRows rest lift S zero
      nonzero covered prepSeed prepPaid readPaid writerPaid prepEarly prepHit B0 Bc m e scale mp (Nat.ne_of_gt ep)
      pB pTape align (fun i hi=>(shortChart i hi).1) ownsA ownsB prepVisits
      readEarly readHit readVisits writeEarly writeHit writeVisits
  let actual:=run C.writer writerSeed writerPaid
  have sameA:out.tapeA=actual.tapeA:=congrArg Configuration.tapeA exactOut
  have sameB:out.tapeB=actual.tapeB:=congrArg Configuration.tapeB exactOut
  have outA:out.headA=c.headA:=(congrArg Configuration.headA exactOut).trans wA
  have outB:out.headB=Bp+Int.ofNat s:=(congrArg Configuration.headB exactOut).trans wB
  have aTape:out.tapeA=y.tapeA:=sameA.trans wTape
  refine ⟨mode,outA,outB,aTape,?_,?_,?_,?_,?_,?_,quiet,visits⟩
  · intro z
    rw [aTape]
    exact yKept z
  · intro i hi
    rw [aTape]
    exact yEnds i hi
  · intro j i hi
    rw [sameB]
    have f:=wData j i hi
    change word (actual.tapeB (writerBase.headB+Int.ofNat (center j-2*m+i))) j=
      E (stationaryTaggedSlotData hp (V (y.tapeA (c.headA+Int.ofNat i)))) j at f
    rw [writerPose,yData i hi] at f
    exact f
  · intro j z outside
    rw [sameB]
    have away (i:Nat) (hi:i<n):z≠writerBase.headB+Int.ofNat (center j-2*m+i) := by
      rw [writerPose]
      exact outside i hi
    have h:=wOther j z away
    change word (actual.tapeB z) j=word (writerBase.tapeB z) j at h
    rw [writerB] at h
    exact h
  · intro i hi
    rw [sameB]
    exact (wHdr i hi).trans (congrFun writerB _)
  · intro z
    rw [sameB]
    exact (wGuide writerPaid z).trans (congrArg (fun w=>stationarySlotPayload gr w) (congrFun writerB _))

end TwoTapes.Physical.Preparation
