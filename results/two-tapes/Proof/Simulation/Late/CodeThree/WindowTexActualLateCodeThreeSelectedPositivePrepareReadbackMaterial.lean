module
public import WindowTexActualLateCodeThreeSelectedPrepareMeasuredMaterial
public import WindowTexActualLateCodeThreeSelectedPositiveReadbackMaterial
public import WindowTexActualLateCodeThreeSelectedReceiptTablesMaterial
public import WindowTexActualLateCodeThreePositiveReadbackMeasuredMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual prepare and readback on the very same physical old
record. The readback's source is the true attained prepare endpoint,
with literal unchanged B chart and genuinely authored record edge.
No separately supplied prepared configuration. -/
theorem texActualLateCodeThreeSelectedPositivePrepareReadbackMaterial {p a b r k g raw:Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g) (filler:Fin p)
    (F:TexSlotCounterLens (r*TexOriginalSharedFrameB p b) raw)
    (shortLoB shortHiB:Fin raw→Bool) (oldHome:Fin (UnitRulerB b)→Bool)
    (c:Configuration 2 (TexActualSuccessShiftA p a) (r*TexOriginalSharedFrameB p b)) (entry:c.state=0)
    (Bp Bc B0:Int) (K m s:Nat) (room:8≤K) (mp:0<m) (sp:0<s) (e:Nat) (ep:0<e)
    (atB:c.headB=Bc) (align:B0+Int.ofNat (m-1)=Bc-2)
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
    (shortLease:∀ i<m,ownsB (B0+Int.ofNat i)) :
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
    (∀ t<prepPaid,(run C.prepared prepSeed t).state≠14) ∧ p.state=14 ∧
    p.headB=Bc-2 ∧ p.tapeB=c.tapeB ∧
    (∀ t≤prepPaid,ownsA (run C.prepared prepSeed t).headA ∧ ownsB (run C.prepared prepSeed t).headB) ∧
    (∀ t<readPaid,(run C.positive readSeed t).state≠(16:Fin 17)) ∧
    y.state=(16:Fin 17) ∧ y.headA=c.headA ∧ y.headB=Bp+Int.ofNat s ∧ y.tapeB=c.tapeB ∧
    (∀ z,stationaryTaggedSlotOld hp (V (y.tapeA z))=stationaryTaggedSlotOld hp (V (c.tapeA z))) ∧
    (∀ i<4*m+1,stationarySlotPayload (by decide:0<2) (y.tapeA (c.headA+Int.ofNat i))=
      if i+1=4*m+1 then (1:Fin 2) else 0) ∧
    (∀ i<4*m+1,stationaryTaggedSlotData hp (V (y.tapeA (c.headA+Int.ofNat i)))=datum i) ∧
    ∀ t≤readPaid,ownsA (run C.positive readSeed t).headA ∧ ownsB (run C.positive readSeed t).headB := by
  intro C V prepSeed prepPaid p readBase readSeed readPaid y datum
  obtain ⟨prepEarly,prepHit,pA,pB,pTape,pEnds,pKept,pVisits⟩:=
    texActualLateCodeThreeSelectedPrepareMeasuredMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
      c entry K m room mp Bc B0 atB align wholeLo wholeHi shortChart ownsA ownsB grant lease park back shortLease
  have rawB:readBase.tapeB=c.tapeB:=pTape
  have childHeader0 (i:Nat) (hi:i<e):(texChildHeaderPackedWriter hd).last
      (unitRulerOld hr (stationarySlotOld gr (readBase.tapeB (Bc+Int.ofNat i))))=decide (i+1=e) := by
    rw [rawB]
    exact childHeader i hi
  have childChart0 (i:Nat) (hi:i<e):(texChildHeaderPackedWriter hd).first
      (unitRulerOld hr (stationarySlotOld gr (readBase.tapeB (Bc+Int.ofNat i))))=decide (i=0) := by
    rw [rawB]
    exact childChart i hi
  have home0 (z:Int) (zl:Bp≤z) (zh:z≤Bc-2):oldHome (stationaryTaggedSlotOld hp
      (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (readBase.tapeB z)))))=decide (z=Bp) := by
    rw [rawB]
    exact homeChart z zl zh
  have parent0 (i:Nat) (hi:i<s):(texChildHeaderPackedWriter hd).last
      (unitRulerOld hr (stationarySlotOld gr (readBase.tapeB (Bp+Int.ofNat i))))=decide (i+1=s) := by
    rw [rawB]
    exact parentChart i hi
  obtain ⟨readEarly,readHit,yA,yB,yTape,yKept,yEnds,yData,_,yVisits⟩:=
    texActualLateCodeThreeSelectedPositiveReadbackMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
      c readBase rfl c.headA Bp Bc K m s room mp sp e ep pA pB wholeLo shortLo shortHi pKept pEnds
      childHeader0 childChart0 parentSpan home0 parent0 ownsA ownsB grant leaseA recordGrant cross
      childLease recordLease opcodeLease parentLease parentRead
  refine ⟨prepEarly,prepHit,pB,pTape,pVisits,readEarly,readHit,yA,yB,
    yTape.trans rawB,?_,?_,?_,yVisits⟩
  · intro z
    exact (yKept z).trans (pKept z)
  · intro i hi
    exact (yEnds (c.headA+Int.ofNat i)).trans (pEnds i hi)
  · intro i hi
    have f:=yData i hi
    change stationaryTaggedSlotData hp (V (y.tapeA (c.headA+Int.ofNat i)))=
      stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
        (stationarySlotOld gr (readBase.tapeB ((Bc+Int.ofNat e)+Int.ofNat i)))))) at f
    rw [rawB] at f
    exact f

end TwoTapes.Physical.Preparation
