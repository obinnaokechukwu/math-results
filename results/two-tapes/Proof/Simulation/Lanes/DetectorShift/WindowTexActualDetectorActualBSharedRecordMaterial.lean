module
public import WindowTexFixedArithBReserve
public import WindowTexOriginalSharedRecordPut
public import WindowTexActualDetectorSelectedSignedCapture

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The fixed detector and the fixed prepared-child allocator read
the same physical B carrier, including the one outer lane/record-left
guide plane. No type cast or fresh physical factor is needed. -/
theorem texActualDetectorActualBShape (r p b : Nat) :
    TexEpochRecordGuideSize r*TexFixedArithFullB p b =
      TexEpochRecordGuideSize r*TexActualDetectorRawB p (TexFixedArithRaw b) := by
  rfl

/-- The genuine stationary child-record writer used for physical
ingress writes exactly the logical tuple subsequently read by the
detector. The outer lane/record guide is preserved. Instantiate b
with TexFixedArithRaw of the actual fixed prepared-child alphabet. -/
theorem texActualDetectorSharedWriterObserved {p b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (w : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (value : Fin p) (edge : Fin 2) (j : Fin k) :
    let raw:=stationarySlotOld (texEpochRecordGuidePos hg) w
    let guide:=stationarySlotPayload (texEpochRecordGuidePos hg) w
    let changed:=texOriginalSharedRecordPut hp hd hh hr raw value edge
    let out:=stationarySlotWord guide changed
    texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) out) j=E value j ∧
    stationarySlotPayload (texEpochRecordGuidePos hg) out=guide := by
  intro raw guide changed out
  have hRaw : stationarySlotOld (texEpochRecordGuidePos hg) out=changed :=
    stationarySlotOld_word (texEpochRecordGuidePos hg) guide changed
  have hGuide : stationarySlotPayload (texEpochRecordGuidePos hg) out=guide :=
    stationarySlotPayload_word (texEpochRecordGuidePos hg) guide changed
  refine ⟨?_,hGuide⟩
  rw [hRaw]
  unfold texActualDetectorRawBLaneWord
  have hBody : unitRulerOld hd (unitRulerOld hh (unitRulerOld hr changed))=
      stationaryTaggedSlotPut hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr raw))) value edge :=
    (texOriginalSharedRecordPutFields hp hd hh hr raw value edge).1
  rw [hBody]
  rw [(stationaryTaggedSlotPutFields hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr raw))) value edge).2.1]

end TwoTapes.Physical.Preparation
