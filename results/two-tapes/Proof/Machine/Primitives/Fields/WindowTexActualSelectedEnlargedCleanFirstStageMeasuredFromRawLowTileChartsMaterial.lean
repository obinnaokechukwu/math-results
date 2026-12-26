module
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
theorem texActualSelectedEnlargedCleanFirstStageMeasuredFromRawLowTileChartsMaterial {p a b k g gamma : Nat}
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
    (ownsA ownsB writeA : Int→Prop)
    (slot : ∀ i≤4*m,ownsA (Aj+Int.ofNat i) ∧ writeA (Aj+Int.ofNat i))
    (shortLease : ∀ i<m,ownsB (B0+Int.ofNat i))
    (homeLease : ∀ z,Bp≤z → z≤Bc-2 → ownsB z)
    (readLease : ∀ i≤s,ownsB (Bp+Int.ofNat i))
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i)) :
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
    (∀ t<len+(cut+total),(R t).state≠exit) ∧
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
    ∀ t≤len+(cut+total),ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro view C cleanB R len cut n bill total out exit
  let gr:=texEpochRecordGuidePos hg
  let F:=texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr
  let G:=texActualOuterGuideSlotCounterLens gr F
  let shortB:=fun (w : Fin (TexEpochRecordGuideSize g*(8*(2*(p*(4*(4*(4*(4*(2*b)))))))))) =>
    stationarySlotOld (h:=4) (by decide : 0<2)
      (stationarySlotPayload (h:=2*(p*(4*(4*(4*(4*(2*b))))))) (by decide : 0<8)
        (stationarySlotOld (h:=8*(2*(p*(4*(4*(4*(4*(2*b)))))))) gr w))
  let shortA:=texActualSelectedFirstStageShortRead ha hA
  let slotA:=fun w=>rulerLowBit (unitRulerBits (texActualSelectedFirstStageNavRead hN hw ha hA w))
  let home:=fun w : Fin (TexFixedArithFullB p b)=>
    decide (stationarySlotPayload (by decide : 0<2)
      (consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hd hr w))=(1:Fin 2))
  let headerLast:=fun w : Fin (TexFixedArithFullB p b)=>
    (texChildHeaderPackedWriter hd).last (unitRulerOld hr w)
  obtain ⟨aLow,aHigh,slots⟩:=texActualSelectedFirstStageALowTileChartsMaterial hp hN hw ha hA c.tapeA Aj K m u room mp shortAChart tileChart
  obtain ⟨bShort,bHigh⟩:=texActualSelectedFirstStageShortBChartMaterial hg h0 hc hb hp hB hd hr c.tapeB B0 Bc m shortBChart arithHigh
  obtain ⟨homeCorridor,homeChart⟩:=texActualSelectedBpHomeChartsMaterial hg h0 hc hb hp hB hd hr c.tapeB Bp Bc blocks L m s mp layout guide
  have static:=texActualSelectedCleanFirstStageConsumeReadersMaterial D hg h0 hc hb hp hB hd hr
  exact texActualCleanFirstDirectStageFromHomesMaterial hp hd hh hr E kp hg gr G c entry
    Aj Bp Bc B0 m s L mp sp atA atB D mirrorChart (fun w=>(static w).1) bHigh shortHigh
    (fun w=>rulerLowBit (shortB w)) (fun w=>rulerHighBit (shortB w)) (fun w=>(static w).2) bShort center left right
    (fun w=>rulerLowBit (unitRulerBits (shortA w)))
    (fun w=>rulerHighBit (unitRulerBits (shortA w))) slotA home headerLast bSpan homeCorridor homeChart
    header aLow aHigh slots marked ownsA ownsB writeA slot shortLease homeLease readLease bLease

end TwoTapes.Physical.Preparation
