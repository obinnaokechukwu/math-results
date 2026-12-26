module
public import WindowTexActualEpochIncomingSlotLens
public import WindowTexOriginalWindowCopybackActualLaneFields
public import WindowTexOriginalSharedRecordPut

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Emitted slot data is (glyph,prefix-valid) in the actual reusable
A payload. The B destination writes that glyph and clears the real
logical head mark of this lane. Every other lane, saved caller/body,
record endpoint, and outer physical guide is preserved by the
actual original selected-lane writer. -/
def texOriginalActualEmittedStationaryLanePut {p b r k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (glyph : Fin g) (w : Fin (r*TexOriginalSharedFrameB p b)) :
    Fin (r*TexOriginalSharedFrameB p b) :=
  let old := stationarySlotOld gr w
  let body := unitRulerOld hd (unitRulerOld hh (unitRulerOld hr old))
  let dst := texOriginalWriteRetainedTrack E lane (glyph,false) (stationaryTaggedSlotData hp body)
  stationarySlotWord (stationarySlotPayload gr w)
    (texOriginalSharedRecordPut hp hd hh hr old dst (stationaryTaggedSlotLast body))

theorem texOriginalActualEmittedStationaryLanePutFields {p b r k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (glyph : Fin g) (w : Fin (r*TexOriginalSharedFrameB p b)) :
    let after := texOriginalActualEmittedStationaryLanePut hp hd hh hr gr E lane glyph w
    let field := fun w j=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w) j
    stationarySlotPayload gr after=stationarySlotPayload gr w ∧
    (∀ j,field after j=(if j=lane then (glyph,false) else field w j)) := by
  intro after field
  let old := stationarySlotOld gr w
  let body := unitRulerOld hd (unitRulerOld hh (unitRulerOld hr old))
  let dst := texOriginalWriteRetainedTrack E lane (glyph,false) (stationaryTaggedSlotData hp body)
  have readback : stationarySlotOld gr after=texOriginalSharedRecordPut hp hd hh hr old dst (stationaryTaggedSlotLast body) :=
    stationarySlotOld_word gr _ _
  refine ⟨stationarySlotPayload_word gr _ _,?_⟩
  intro j
  have lex := (texOriginalSharedRecordPutFields hp hd hh hr old dst (stationaryTaggedSlotLast body)).1
  have fields := (stationaryTaggedSlotPutFields hp body dst (stationaryTaggedSlotLast body)).2.1
  unfold field texSharedWindowLaneWord
  rw [readback,lex,fields]
  exact texOriginalWriteRetainedTrackFields E lane j (glyph,false) (stationaryTaggedSlotData hp body)

end TwoTapes.Physical.Preparation
