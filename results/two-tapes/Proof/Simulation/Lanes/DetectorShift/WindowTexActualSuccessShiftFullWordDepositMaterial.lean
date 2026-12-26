module
public import WindowTexActualSuccessShiftMirrorRawControlMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal full-value selected local W writer. Unlike an incoming
strip's validity, the Bool of this scratch tuple is the genuine
logical head mark. The glyph is copied even when that Bool is
false. No filler is ever substituted for a nonmarked data cell. -/
def texEpochInitialWindowDepositWord {p b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (hg : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (v : Fin g×Bool) :=
  let old:=stationarySlotOld (texEpochRecordGuidePos hg) w
  let body:=unitRulerOld hd (unitRulerOld hh (unitRulerOld hr old))
  let dst:=texOriginalWriteRetainedTrack E lane v (stationaryTaggedSlotData hp body)
  stationarySlotWord (stationarySlotPayload (texEpochRecordGuidePos hg) w)
    (texOriginalSharedRecordPut hp hd hh hr old dst (stationaryTaggedSlotLast body))

theorem texEpochInitialWindowDepositWordFields {p b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (hg : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (v : Fin g×Bool) :
    let y:=texEpochInitialWindowDepositWord hp hd hh hr E lane hg w v
    (∀ j,texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) y) j=
      if j=lane then v else texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j) ∧
    texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) y)=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) w) ∧
    stationarySlotPayload (texEpochRecordGuidePos hg) y=stationarySlotPayload (texEpochRecordGuidePos hg) w := by
  intro y
  let old:=stationarySlotOld (texEpochRecordGuidePos hg) w
  let body:=unitRulerOld hd (unitRulerOld hh (unitRulerOld hr old))
  let dst:=texOriginalWriteRetainedTrack E lane v (stationaryTaggedSlotData hp body)
  let new:=texOriginalSharedRecordPut hp hd hh hr old dst (stationaryTaggedSlotLast body)
  have raw : stationarySlotOld (texEpochRecordGuidePos hg) y=new := stationarySlotOld_word (texEpochRecordGuidePos hg) _ _
  refine ⟨?_,?_,stationarySlotPayload_word (texEpochRecordGuidePos hg) _ _⟩
  · intro j
    have observer : texActualDetectorRawBLaneWord hp hd hh hr E
        (stationarySlotOld (texEpochRecordGuidePos hg) y) j=E dst j :=
      (texActualDetectorSharedWriterObserved hp hd hh hr hg E w dst (stationaryTaggedSlotLast body) j).1
    exact observer.trans (texOriginalWriteRetainedTrackFields E lane j v (stationaryTaggedSlotData hp body))
  · rw [raw]
    exact texEpochMirrorRawControlPutHeld hp hd hh hr old dst

end TwoTapes.Physical.Preparation
