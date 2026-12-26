module
public import WindowTexOriginalActualEmittedStationaryLanePut
public import WindowTexActualSuccessShiftMirrorRawControlMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual emitted stationary glyph writer preserves every raw
mirror and control field; validity is not copied as a head mark. -/
theorem texActualEmittedStationaryLanePutMirrorHeldMaterial {p b r k g:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g) (lane:Fin k) (glyph:Fin g) (w:Fin (r*TexOriginalSharedFrameB p b)) :
    let after : Fin (r*TexOriginalSharedFrameB p b) := @texOriginalActualEmittedStationaryLanePut p b r k g hp hd hh hr gr E lane glyph w
    let old : Fin (TexOriginalSharedFrameB p b) := stationarySlotOld (h:=TexOriginalSharedFrameB p b) gr w
    let body : Fin (2*(p*UnitRulerB b)) := @unitRulerOld (2*(p*(UnitRulerB b))) hd (@unitRulerOld (UnitRulerB (2*(p*(UnitRulerB b)))) hh (@unitRulerOld (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) hr old))
    let _dst : Fin p := texOriginalWriteRetainedTrack E lane (glyph,false) (@stationaryTaggedSlotData p (UnitRulerB b) hp body)
    texEpochMirrorRawControl (p:=p) (b:=b) hp hd hh hr (stationarySlotOld (h:=TexOriginalSharedFrameB p b) gr after)=
      texEpochMirrorRawControl (p:=p) (b:=b) hp hd hh hr old := by
  intro after old body dst
  let newWord : Fin (TexOriginalSharedFrameB p b) := texOriginalSharedRecordPut (p:=p) (b:=b) hp hd hh hr old dst (@stationaryTaggedSlotLast p (UnitRulerB b) body)
  have raw : stationarySlotOld (h:=TexOriginalSharedFrameB p b) gr after = newWord :=
    stationarySlotOld_word gr _ _
  have held : texEpochMirrorRawControl (p:=p) (b:=b) hp hd hh hr newWord =
      texEpochMirrorRawControl (p:=p) (b:=b) hp hd hh hr old :=
    texEpochMirrorRawControlPutHeld (p:=p) (b:=b) hp hd hh hr old dst
  exact (congrArg (texEpochMirrorRawControl (p:=p) (b:=b) hp hd hh hr) raw).trans held

end TwoTapes.Physical.Preparation
