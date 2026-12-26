module
public import WindowTexActualSelectedEnlargedCleanFirstIngressMeasuredMaterial
public import WindowTexActualSelectedEnlargedCleanFirstIngressMeasuredRecordLeftOnlyMaterial
public import WindowTexActualFirstIngressPositiveRecordLeftFromMeasuredStageMaterial
public import WindowTexActualFirstIngressZeroRecordLeftFromMeasuredStageMaterial
public import WindowTexActualSelectedCleanFirstDirectConcreteBankIdentitiesMaterial
public import WindowTexActualFirstIngressPositiveMeasuredOutcomeMaterial
public import WindowTexActualFirstIngressZeroMeasuredOutcomeMaterial
public import WindowTexActualSelectedEnlargedCleanFirstStageMeasuredFromRawLowTileChartsMaterial
public import WindowTexActualSelectedCleanStageBranchReadbackMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualSelectedCleanFirstDirectConcreteBanksMaterial
public import WindowTexActualCleanFirstDirectStageFromHomesMaterial
public import WindowTexActualSelectedCleanFirstStageConsumeReadersMaterial
public import WindowTexActualSelectedBpHomeChartsMaterial
public import WindowTexActualSelectedFirstStageShortBChartMaterial
public import WindowTexActualSelectedFirstStageALowTileChartsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The physical block count is independent of the logical lane count k.
The chosen fixed stage field is measured from its genuine raw
physical input charts. Its original mirror seek, 15-mode stage and
all-lane copy are retained, not replaced by a supplied trace. The
marks are the incoming parent record's chart; the short A, slot A,
short B, arithmetic high and two-ended guide observations are
derived from their exact physical readers. -/
theorem texActualSelectedEnlargedCleanFirstIngressMeasuredRecordLeftMaterial {p a b k g gamma : Nat}
    (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<g) (kp : 0<k)
    (D : (Fin (k+1)→Bool)≃Fin g) (E : Fin p≃TexOriginalLogicalRecord k gamma)
    (blocks : Nat)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p a)
      (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (entry : c.state=0)
    (Aj Bp Bc B0 : Int) (m s L K u : Nat)
    (mp : 0<m) (sp : 0<s) (room : 8≤K)
    (atA : c.headA=Aj) (atB : c.headB=Bp)
    (layout : Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m))
    (mirrorChart : ∀ z,Bp≤z → z≤Bc-2 →
      texEpochMirrorHighMarker D hg (c.tapeB z)=decide (z=Bc-2))
    (arithHigh : rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bc-2)))))=true)
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (shortBChart : ∀ i<m,let w:=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (B0+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m))
    (center : Fin k→Nat) (left : ∀ j,2*m≤center j) (right : ∀ j,center j+2*m≤4*L)
    (guide : ∀ z,Bp≤z → z≤Bc-1 →
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (c.tapeB z)=
        if z=Bp ∨ z=Bc-1 then 1 else 0)
    (bSpan : Bp≤Bc-2)
    (header : ∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bp+Int.ofNat i))))=decide (i+1=s))
    (shortAChart : ∀ i<m,let w:=stationarySlotOld (by decide : 0<2) (c.tapeA (Aj+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i+1=m))
    (tileChart : ∀ j<2^u,∀ t<K*m,
      let w:=stationarySlotOld (by decide : 0<2) (c.tapeA (Aj+Int.ofNat (j*(K*m)+t)))
      let nav:=texSelectedAllocatorNavRead hN hw ha hA hp w
      rulerLowBit (unitRulerBits nav)=decide (t=0))
    (marked : ∀ j i,i≤4*L → (texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg)
        (c.tapeB ((Bp+Int.ofNat s)+Int.ofNat i))) j).2=decide (i=center j))
    (e : Nat) (mScale : m=2^e) (eScale : e=texShortExponent s)
    (corrected : ∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e))
    (ownsA ownsB writeA writeB : Int→Prop)
    (slot : ∀ i≤4*m,ownsA (Aj+Int.ofNat i) ∧ writeA (Aj+Int.ofNat i))
    (shortLease : ∀ i<m,ownsB (B0+Int.ofNat i))
    (homeLease : ∀ z,Bp≤z → z≤Bc-2 → ownsB z)
    (readLease : ∀ i≤s,ownsB (Bp+Int.ofNat i))
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i))
    (parentRight : ownsB (Bc-1) ∧ writeB (Bc-1))
    (childHeader : ∀ i≤e,ownsB (Bc+Int.ofNat i) ∧ writeB (Bc+Int.ofNat i))
    (childRecord : ∀ i≤4*m,ownsB ((Bc+Int.ofNat e)+Int.ofNat i) ∧ writeB ((Bc+Int.ofNat e)+Int.ofNat i))
    (childBack : ∀ i≤e,ownsB ((Bc+Int.ofNat e)-Int.ofNat i)) :
    let view:=texOriginalDirectActualAFieldOrder
      (h:=TexChildHeaderAlphabet (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))) hp
    let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kp D E
    let cleanB:=overwrite c.tapeB (Bc-2) (texEpochTemporaryMirrorConsumeMaterial D hg (c.tapeB (Bc-2)))
    let R:=run C.stage (phaseSpliceOldCfg (15+(11*k+1)) c)
    let len:=((Bc-2)-Bp).toNat+1
    let cut:=(1+(4*m+2))+((4*m+1)+((Bc-2-Bp).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let total:=(List.ofFn bill).sum
    let out:=R (len+(cut+total))
    let exit:=phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k)))
    let gr:=texEpochRecordGuidePos hg
    let _pickHigh:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
      (stationarySlotOld (by decide : 0<2) w)))
    let lowDecode:=fun (t : Fin 2 × Fin 2 × Fin 2 × Fin p ×
      Fin (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))) =>
      rulerLowBit (unitRulerBits (unitRulerOld hN (unitRulerOld hw (unitRulerOld ha t.2.2.2.2))))
    let _slotLow:=fun w=>lowDecode (texActualDonorProtectedMaterial hp hA w)
    let home:=fun w:Fin (TexFixedArithFullB p b)=>
      decide (stationarySlotPayload (by decide : 0<2)
        (consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hd hr w))=(1:Fin 2))
    let _outerHome:=fun w=>home (stationarySlotOld gr w)
    let _headerLast:=fun w=>(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr w))
    let _rightGuide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    let _shelf:=fun w=>texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr w)
    let stageSeed:=phaseSpliceOldCfg (15+(11*k+1)) c
    let stagePaid:=len+(cut+total)
    let aTime:=((Bc-1)-(Bp+Int.ofNat s)).toNat+1+1
    let pTime:=(s+1)+(e+(e+e))+s
    let localPaid:=if e=0 then aTime+11+2 else pTime+aTime+(e+(e+e)+2+e)+(n+(n+n+(e+e)))
    ((∀ t<len+(cut+total),(R t).state≠exit) ∧
    out.state=exit ∧ out.headA=Aj ∧ out.headB=Bp+Int.ofNat s ∧ out.tapeB=cleanB ∧
    (∀ z,z≠Bc-2 → out.tapeB z=c.tapeB z) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,∀ j,j≠Fin.last k → texEpochLaneGuideRead D hg (out.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    texEpochRecordLeftRead hg (out.tapeB (Bc-2))=false ∧
    texEpochLaneGuideRead D hg (out.tapeB (Bc-2)) (Fin.last k)=false ∧
    texEpochMirrorHighMarker D hg (out.tapeB (Bc-2))=false ∧
    (∀ j i,i<n → E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld
      (view (out.tapeA (Aj+Int.ofNat i))))) j=
      texSharedWindowLaneWord hp hd hh hr E
        (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center j-2*m+i)))) j) ∧
    (∀ z,stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (view (out.tapeA z)))=
      stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (view (c.tapeA z)))) ∧
    (∀ i<n,stationarySlotPayload (by decide : 0<2) (out.tapeA (Aj+Int.ofNat i))=(if i+1=n then 1 else 0)) ∧
    ∀ t≤len+(cut+total),ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    TexActualFirstIngressMeasuredOutcomeMaterial hp hA hd hr hg C stageSeed stagePaid localPaid e m Bc ownsA ownsB ∧
    (∀ i≤4*m,texEpochRecordLeftRead hg ((run (texActualR6FirstDirectFixedIngressTableMaterial C)
      (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 stageSeed))) (stagePaid+1+localPaid)).tapeB
      ((Bc+Int.ofNat e)+Int.ofNat i))=decide (i=0)) := by
  intro view C cleanB R len cut n bill total out exit gr pickHigh lowDecode slotLow home outerHome headerLast rightGuide shelf
    stageSeed stagePaid aTime pTime localPaid
  have measured:=texActualSelectedEnlargedCleanFirstIngressMeasuredMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kp D E blocks c entry
    Aj Bp Bc B0 m s L K u mp sp room atA atB layout mirrorChart arithHigh shortHigh shortBChart center left right
    guide bSpan header shortAChart tileChart marked e mScale eScale corrected ownsA ownsB writeA writeB
    slot shortLease homeLease readLease bLease parentRight childHeader childRecord childBack
  have recordLeft:=texActualSelectedEnlargedCleanFirstIngressMeasuredRecordLeftOnlyMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kp D E blocks c entry
    Aj Bp Bc B0 m s L K u mp sp room atA atB layout mirrorChart arithHigh shortHigh shortBChart center left right
    guide bSpan header shortAChart tileChart marked e mScale eScale corrected ownsA ownsB writeA writeB
    slot shortLease homeLease readLease bLease parentRight childHeader childRecord childBack
  have raw:=texActualFirstIngressRecordLeftOutcomeReadMaterial hg C stageSeed stagePaid localPaid e m Bc recordLeft
  exact ⟨measured.1,measured.2,raw⟩

end TwoTapes.Physical.Preparation
