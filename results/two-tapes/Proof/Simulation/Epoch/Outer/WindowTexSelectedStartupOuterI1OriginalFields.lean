module
public import WindowTexSelectedFullStartupRawDeepFields
public import WindowTexSelectedFullStartupStationaryData
public import WindowTexActualSelectedFullStartupOuterTable
public import WindowTexActualSelectedFrameI1RawColumnsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Same actual selected startup up to the allocator producer, with
the two literal outer overlays. The four independent original
observations are retained on every prefix of precisely this table.
This is not an inference from the later A-home/right-corner endpoint. -/
theorem texSelectedFullStartupOuterOriginalFieldsEveryPrefix {r a p b g : Nat} (hg : 0<g)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (k K : Nat)
    (seed : Configuration 116 (2*TexSelectedAllocatorFullA r a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (t : Nat) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let T:=texActualSelectedFullStartupOuterTable hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K
    let out:=run T (texActualSelectedFullStartupOuterSeed k K seed) t
    let A:=fun w : Fin (2*TexSelectedAllocatorFullA r a)=>
      texSelectedStartupDeepA ha0 hN hw ha hA hr (stationarySlotOld (by decide : 0<2) w)
    let B:=fun w : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)=>
      texSelectedStartupDeepB h0 hc hb hp hB hbody hret (stationarySlotOld (texEpochRecordGuidePos hg) w)
    let E:=fun w : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)=>
      stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret (stationarySlotOld (texEpochRecordGuidePos hg) w)))
    let D:=fun w : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)=>
      texSelectedStartupStationaryData (b:=b) hp hbody hret (stationarySlotOld (texEpochRecordGuidePos hg) w)
    ∀ z,A (out.tapeA z)=A (seed.tapeA z) ∧
      B (out.tapeB z)=B (seed.tapeB z) ∧ E (out.tapeB z)=E (seed.tapeB z) ∧
      D (out.tapeB z)=D (seed.tapeB z) := by
  intro base T out A B E D
  let Raw:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K
  let start:=texActualSelectedFullStartupRawSeed k K (texActualSelectedOuterStartupProject hg seed)
  let Q:=run Raw start t
  let rawData:=texSelectedStartupStationaryData (b:=b) hp hbody hret
  let dummy:=fun _ : Fin (TexSelectedAllocatorFullA r a)=>(0:Fin 1)
  have same : texActualSelectedOuterStartupProject hg out=Q :=
    (texActualSelectedFullStartupOuterRun hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K seed t).1
  obtain ⟨_,_,deepA,deepB,ends⟩:=texSelectedFullStartupRawDeepEveryPrefix ha0 hN hw ha hA hr h0 hc hb hs hinner hp hB hbody hret k K start t
  have dataRows:=texSelectedFullStartupRawDataRows ha0 hN hw ha hA hr h0 hc hb hs hinner hp hB hbody hret k K
  have dataHeld:=(texActualObserverRowsEveryPrefixMaterial Raw dummy rawData
    (fun q x y=>⟨rfl,dataRows q x y⟩) start t).2
  intro z
  have aEq:=congrArg (fun x=>x.tapeA z) same
  have bEq:=congrArg (fun x=>x.tapeB z) same
  change stationarySlotOld (by decide : 0<2) (out.tapeA z)=Q.tapeA z at aEq
  change stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z)=Q.tapeB z at bEq
  exact ⟨(congrArg (texSelectedStartupDeepA ha0 hN hw ha hA hr) aEq).trans (deepA z),
    (congrArg (texSelectedStartupDeepB h0 hc hb hp hB hbody hret) bEq).trans (deepB z),
    (congrArg (fun w=>stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret w))) bEq).trans (ends z),
    (congrArg rawData bEq).trans (dataHeld z)⟩

/-- Actual selected parent's I1 is a chart of the original physical
B data. If that independent raw tuple is held at the original address,
the same finite E gives exactly the same symbol and centered mark.
No incoming logical record, coordinates, or child's marks are
re-elected. This is a field transport lemma; callers must prove
the real physical preservation, not assume a completed startup. -/
theorem texSelectedStartupStationaryColumnsOfActualI1 {q q' r a p b h k g : Nat}
    (hg : 0<h)
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (enc : Fin p≃(Fin k→Fin g×Bool))
    (c : Configuration q (2*TexSelectedAllocatorFullA r a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (out : Configuration q' (2*TexSelectedAllocatorFullA r a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (A1 Bparent : Int) (s L : Nat)
    (symbol : Fin k→Int→Fin g) (entryHead : Fin k→Int) (ownsB : Int→Prop) :
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hr hB hp hd hret raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let D:=fun w : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)=>
      texSelectedStartupStationaryData (b:=b) hp hd hret (stationarySlotOld (texEpochRecordGuidePos hg) w)
    TexStationaryParentI1 U V c A1 Bparent s L symbol entryHead ownsB →
    (∀ z,D (out.tapeB z)=D (c.tapeB z)) →
    ∀ i<4*L+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hret hg enc
        (out.tapeB (Bparent+Int.ofNat s+Int.ofNat i)) j=
      (symbol j (entryHead j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L)) := by
  intro raw base U V D I1 held i hi j
  let addr:=Bparent+Int.ofNat s+Int.ofNat i
  have readFields:=texActualSelectedFullReaderColumnMaterial hA hr hB hp hd hret hg raw enc (c.tapeB addr) j
  have old:=I1.columns i hi j
  have first : (texActualSelectedRecordColumnMaterial hp hd hret hg enc (c.tapeB addr) j).1=
      symbol j (entryHead j+Int.ofNat i-Int.ofNat (2*L)) := readFields.1.symm.trans old.1
  have second : (texActualSelectedRecordColumnMaterial hp hd hret hg enc (c.tapeB addr) j).2=decide (i=2*L) :=
    readFields.2.1.symm.trans old.2
  have equal : texActualSelectedRecordColumnMaterial hp hd hret hg enc (out.tapeB addr) j=
      texActualSelectedRecordColumnMaterial hp hd hret hg enc (c.tapeB addr) j :=
    congrArg (fun x=>enc x j) (held addr)
  exact equal.trans (Prod.ext first second)

end TwoTapes.Physical.Preparation
