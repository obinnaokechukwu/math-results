module
public import WindowTexActualSelectedEnlargedCleanFirstIngressMeasuredMaterialPrefixRawB
public import WindowTexActualSelectedFirstStageCenteredIngressChartsMaterial
public import WindowTexActualSelectedFirstIngressChildFrameLeasesMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual same reached clean enlarged local C caller cell Bp bit
from the real raw startup charts and validated physical local positive
or zero branch. All physical leases follow from the same parent
rectangles; no independent logical or physical execution invented. -/
theorem texActualSelectedEnlargedCleanReachedFirstIngressPrefixRawBMaterial {p a b h k g : Nat}
    (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<h) (kp : 0<k)
    (mirrorCodec : (Fin (k+1)→Bool)≃Fin h) (enc : Fin p≃(Fin k→Fin g×Bool))
    (blocks : Nat)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (entry : c.state=0) (s K : Nat) (positive : 0<s) (KRoom : 8≤K)
    (A1 Bparent : Int) (atA : c.headA=A1) (atB : c.headB=Bparent)
    (logical : TexActualVirtualRecordMaterial k g)
    (ownsA ownsB writesA writesB : Int→Prop) :
    let L:=2^s
    let e:=texShortExponent s
    let u:=texShortScale s
    let m:=2^e
    let B0:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let SB:=blocks+15
    let center:=fun _ : Fin k=>2*L
    let gr:=texEpochRecordGuidePos hg
    (s+4*L+1+(blocks+2)*m≤SB*L) →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bparent≤z → z<Bparent+Int.ofNat (SB*L) → ownsB z∧writesB z) →
    (∀ z,Bparent≤z → z≤Bc-2 → texEpochMirrorHighMarker mirrorCodec hg (c.tapeB z)=decide (z=Bc-2)) →
    rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld gr (c.tapeB (Bc-2)))))=true →
    (∀ i<m,let w:=stationarySlotOld gr (c.tapeB (B0+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m)) →
    (∀ z,Bparent≤z → z≤Bc-1 → texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (c.tapeB z)=
      (if z=Bparent ∨ z=Bc-1 then 1 else 0)) →
    (∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bparent+Int.ofNat i))))=decide (i+1=s)) →
    (∀ i<m,let w:=stationarySlotOld (by decide : 0<2) (c.tapeA (A1+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i+1=m)) →
    (∀ j<2^u,∀ t<K*m,let w:=stationarySlotOld (by decide : 0<2) (c.tapeA (A1+Int.ofNat (j*(K*m)+t)))
      rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp w))=decide (t=0)) →
    (∀ i<4*L+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg enc (c.tapeB (Bparent+Int.ofNat s+Int.ofNat i)) j=
        (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L))) →
    (∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr (c.tapeB (Bparent+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e)) →
    let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kp mirrorCodec enc
    let stageSeed:=phaseSpliceOldCfg (15+(11*k+1)) c
    let len:=((Bc-2)-Bparent).toNat+1
    let cut:=(1+(4*m+2))+((4*m+1)+((Bc-2-Bparent).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let stagePaid:=len+(cut+(List.ofFn bill).sum)
    let aTime:=((Bc-1)-(Bparent+Int.ofNat s)).toNat+1+1
    let pTime:=(s+1)+(e+(e+e))+s
    let localPaid:=if e=0 then aTime+11+2 else pTime+aTime+(e+(e+e)+2+e)+(n+(n+n+(e+e)))
    let R:=run (texActualR6FirstDirectFixedIngressTableMaterial C)
      (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 stageSeed)))
    ∀ t≤stagePaid+1+localPaid,∀ z,z<Bc-1 →
      stationarySlotOld (p:=TexEpochRecordGuideSize h) (h:=TexFixedArithFullB p b) gr ((R t).tapeB z)=
      stationarySlotOld (p:=TexEpochRecordGuideSize h) (h:=TexFixedArithFullB p b) gr (c.tapeB z) :=by
  intro L e u m B0 Bc SB center gr bRoom aRect bRect marker arithHigh shortB guide header shortA tiles parentColumns corrected
    C stageSeed len cut n bill stagePaid aTime pTime localPaid R
  obtain ⟨stageLeases,parentRight,childHeader,childRecord,childBack⟩ :=
    texActualSelectedFirstIngressChildFrameLeasesMaterial s blocks K positive KRoom A1 Bparent
      ownsA ownsB writesA writesB bRoom aRect bRect
  obtain ⟨mp,_mFit,shortHigh,bSpan,slot,shortLease,homeLease,readLease,bLease⟩:=stageLeases
  obtain ⟨_,_,left,right,marked⟩ :=
    texActualSelectedFirstStageCenteredIngressChartsMaterial hp hd hh hr hg enc logical s Bparent c.tapeB parentColumns
  exact texActualSelectedEnlargedCleanFirstIngressMeasuredMaterialPrefixRawB hp hN hw ha hA h0 hc hb hB hd hh hr hg kp
    mirrorCodec enc blocks c entry A1 Bparent Bc B0 m s L K u mp positive KRoom atA atB rfl marker arithHigh shortHigh shortB center left right
    guide bSpan header shortA tiles marked e rfl rfl corrected ownsA ownsB writesA writesB
    slot shortLease homeLease readLease bLease parentRight childHeader childRecord childBack

end TwoTapes.Physical.Preparation
