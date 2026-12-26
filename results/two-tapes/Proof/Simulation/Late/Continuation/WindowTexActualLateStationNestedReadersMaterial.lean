module
public import WindowTexActualOuterPreparedUnitReaderFieldsMaterial
public import WindowTexActualOuterASelectedCountCodecMaterial
public import WindowTexOriginalWindowCopybackActualLaneFields

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The original raw lane observer and the nested selected recursive
reader are the same literal physical payload. The actual outer A-only
wrapper does not change the B projection. This is the reader identity
needed to convert a reached late stationary chart to the I4 chart. -/
theorem texActualLateStationNestedReadersMaterial {a b r p pa pb h k g:Nat}
    (hA:0<ConsumedPackedA a) (hrA:0<r) (hb:0<b) (hp:0<p)
    (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<h)
    (raw:UnaryCountCodec (ConsumedPackedA a) b pa pb)
    (E:Fin p≃TexOriginalLogicalRecord k g) :
    let gr:=texEpochRecordGuidePos hg
    let U:=texActualOuterASelectedCountCodecMaterial
      (texOriginalActualOuterGuideCountCodec (texPreparedBankCountCodec hA hrA hb hp hd hr raw) hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    ∀ (w:Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) (j:Fin k),
      V.symbol (U.keepB w) j=(texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w) j).1 ∧
      V.marked (U.keepB w) j=(texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w) j).2 := by
  intro gr U V w j
  have fields:=texActualOuterPreparedUnitReaderFieldsMaterial hA hrA hb hp hd hr hg raw E w j
  exact ⟨fields.1,fields.2.1⟩

end TwoTapes.Physical.Preparation
