module
public import WindowTexActualDetectorActualBSharedRecordMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- All physically independent navigation/header/return bits and
the old body below the selected record tuple. The temporary local
mirror writer may change one tuple lane only. -/
def texEpochMirrorRawControl {p b : Nat} (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (w : Fin (TexOriginalSharedFrameB p b)) :=
  let h2 := unitRulerOld hr w
  let h1 := unitRulerOld hh h2
  let body := unitRulerOld hd h1
  (unitRulerBits w,unitRulerBits h2,unitRulerBits h1,stationaryTaggedSlotLast body,stationaryTaggedSlotOld hp body)

theorem texEpochMirrorRawControlPutHeld {p b : Nat} (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (w : Fin (TexOriginalSharedFrameB p b))
    (v : Fin p) :
    let body := unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w))
    let y := texOriginalSharedRecordPut hp hd hh hr w v (stationaryTaggedSlotLast body)
    texEpochMirrorRawControl hp hd hh hr y=texEpochMirrorRawControl hp hd hh hr w := by
  intro body y
  obtain ⟨raw,h0,h1,h2⟩ := texOriginalSharedRecordPutFields hp hd hh hr w v (stationaryTaggedSlotLast body)
  obtain ⟨old,_,edge⟩ := stationaryTaggedSlotPutFields hp body v (stationaryTaggedSlotLast body)
  unfold texEpochMirrorRawControl
  dsimp only
  rw [h0,h1,h2,raw,edge,old]

end TwoTapes.Physical.Preparation
