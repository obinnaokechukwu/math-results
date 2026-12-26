module
public import WindowTexActualLateCodeThreePreparedAChartMaterial
public import WindowTexActualLateCodeThreeSelectedReceiptTablesMaterial
public import WindowTexActualLateCodeThreePositiveReadbackMeasuredMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected readback after prepare from true physical old
word custody, real independently authored endpoint, and real
parent/child header charts. The chosen bank is literal measured
readback, preserving exact physical old fields and returned data. -/
theorem texActualLateCodeThreeSelectedPositiveReadbackMaterial {p a b r k g raw Q:Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g) (filler:Fin p)
    (F:TexSlotCounterLens (r*TexOriginalSharedFrameB p b) raw)
    (shortLoB shortHiB:Fin raw→Bool) (oldHome:Fin (UnitRulerB b)→Bool)
    (c0:Configuration Q (TexActualSuccessShiftA p a) (r*TexOriginalSharedFrameB p b))
    (c:Configuration 2 (TexActualSuccessShiftA p a) (r*TexOriginalSharedFrameB p b)) (entry:c.state=0)
    (Aj Bp Bc:Int) (K m s:Nat) (room:8≤K) (mp:0<m) (sp:0<s) (e:Nat) (ep:0<e)
    (atA:c.headA=Aj+Int.ofNat (4*m)) (atB:c.headB=Bc-2)
    (wholeLo:∀ i<K*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
       (c0.tapeA (Aj+Int.ofNat i))))=decide (i=0))
    (shortLo:∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA
       (c0.tapeA (Aj+Int.ofNat i)))=decide (i=0))
    (shortHi:∀ i<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
       (c0.tapeA (Aj+Int.ofNat i)))=decide (i+1=m))
    (kept:∀ z,stationaryTaggedSlotOld hp
      (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp (c.tapeA z))=
      stationaryTaggedSlotOld hp
      (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp (c0.tapeA z)))
    (ends:∀ i<4*m+1,stationarySlotPayload (by decide : 0<2) (c.tapeA (Aj+Int.ofNat i))=
      if i+1=4*m+1 then (1:Fin 2) else 0)
    (childHeader:∀ i<e,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bc+Int.ofNat i))))=decide (i+1=e))
    (childChart:∀ i<e,(texChildHeaderPackedWriter hd).first (unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bc+Int.ofNat i))))=decide (i=0))
    (parentSpan:Bp≤Bc-2)
    (homeChart:∀ z,Bp≤z → z≤Bc-2 → oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (c.tapeB z)))))=decide (z=Bp))
    (parentChart:∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i))))=decide (i+1=s))
    (ownsA ownsB grant:Int→Prop)
    (leaseA:∀ z,Aj≤z → z≤Aj+Int.ofNat (4*m) → ownsA z)
    (recordGrant:∀ i≤4*m,ownsA (Aj+Int.ofNat i) ∧ grant (Aj+Int.ofNat i))
    (cross:∀ i≤2,ownsB (Bc-2+Int.ofNat i))
    (childLease:∀ i≤e,ownsB (Bc+Int.ofNat i))
    (recordLease:∀ i≤4*m,ownsB ((Bc+Int.ofNat e)+Int.ofNat i))
    (opcodeLease:ownsB (Bc-1))
    (parentLease:∀ z,Bp≤z → z≤Bc-2 → ownsB z) (parentRead:∀ i≤s,ownsB (Bp+Int.ofNat i)) :
    let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
    let V:=texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp
    let seed:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 3 c)))
    let paid:=((((4*m+1)+2)+e)+(4*m+1))+(((4*m+1)+(e+1))+1+((Bc-2-Bp).toNat+1+s))
    let y:=run C.positive seed paid
    let datum:=fun i=>stationaryTaggedSlotData hp
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr (c.tapeB ((Bc+Int.ofNat e)+Int.ofNat i))))))
    (∀ t<paid,(run C.positive seed t).state≠(16:Fin 17)) ∧
    y.state=(16:Fin 17) ∧ y.headA=Aj ∧ y.headB=Bp+Int.ofNat s ∧ y.tapeB=c.tapeB ∧
    (∀ z,stationaryTaggedSlotOld hp (V (y.tapeA z))=stationaryTaggedSlotOld hp (V (c.tapeA z))) ∧
    (∀ z,stationarySlotPayload (by decide : 0<2) (y.tapeA z)=stationarySlotPayload (by decide : 0<2) (c.tapeA z)) ∧
    (∀ i<4*m+1,stationaryTaggedSlotData hp (V (y.tapeA (Aj+Int.ofNat i)))=datum i) ∧
    (∀ z,(∀ i<4*m+1,z≠Aj+Int.ofNat i)→y.tapeA z=c.tapeA z) ∧
    ∀ t≤paid,ownsA (run C.positive seed t).headA ∧ ownsB (run C.positive seed t).headB := by
  intro C V seed paid y datum
  let low:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let childFirst:=fun w:Fin (r*TexOriginalSharedFrameB p b)=>(texChildHeaderPackedWriter hd).first (unitRulerOld hr (stationarySlotOld gr w))
  let childLast:=fun w:Fin (r*TexOriginalSharedFrameB p b)=>(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr w))
  let parentHome:=fun w:Fin (r*TexOriginalSharedFrameB p b)=>oldHome
    (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr w))))
  obtain ⟨lo,fac,_,_,_⟩:=texActualLateCodeThreePreparedAChartMaterial hN hw ha hA hp c0 c Aj K m room mp
    wholeLo shortLo shortHi kept
  exact texActualLateCodeThreePositiveReadbackMeasuredMaterial (h:=TexActualDetectorDeepRawA a) hp hd hh hr gr low
    childFirst childLast parentHome childLast c entry Aj Bp Bc m s sp e ep atA atB lo fac ends
    childHeader childChart parentSpan homeChart parentChart ownsA ownsB grant leaseA recordGrant cross
    childLease recordLease opcodeLease parentLease parentRead

end TwoTapes.Physical.Preparation
