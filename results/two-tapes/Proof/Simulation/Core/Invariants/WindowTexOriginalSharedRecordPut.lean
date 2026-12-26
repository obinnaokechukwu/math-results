module
public import WindowTexOriginalSharedFrameCarrierMaterial
public import WindowUnaryStationarySourceDrivenCopy

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Replace only the payload and the source endpoint on the already
installed child record word. All four independent Fin4 coordinates
survive: raw navigation guide, two header flags, and caller opcode. -/
def texOriginalSharedRecordPut {p b : Nat} (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old : Fin (TexOriginalSharedFrameB p b)) (value : Fin p) (edge : Fin 2) :
    Fin (TexOriginalSharedFrameB p b) :=
  let h2 := unitRulerOld hr old
  let h1 := unitRulerOld hh h2
  let body := unitRulerOld hd h1
  let next := stationaryTaggedSlotPut hp body value edge
  unitRulerPack hr (unitRulerPack hh (unitRulerPack hd next (unitRulerBits h1)) (unitRulerBits h2)) (unitRulerBits old)

theorem texOriginalSharedRecordPutFields {p b : Nat} (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old : Fin (TexOriginalSharedFrameB p b)) (value : Fin p) (edge : Fin 2) :
    let h2 := unitRulerOld hr old
    let h1 := unitRulerOld hh h2
    let body := unitRulerOld hd h1
    let out := texOriginalSharedRecordPut hp hd hh hr old value edge
    let out2 := unitRulerOld hr out
    let out1 := unitRulerOld hh out2
    let outBody := unitRulerOld hd out1
    outBody=stationaryTaggedSlotPut hp body value edge ∧
    unitRulerBits out=unitRulerBits old ∧
    unitRulerBits out2=unitRulerBits h2 ∧
    unitRulerBits out1=unitRulerBits h1 := by
  intro h2 h1 body out out2 out1 outBody
  let w := stationaryTaggedSlotPut hp body value edge
  let x := unitRulerPack hd w (unitRulerBits h1)
  let y := unitRulerPack hh x (unitRulerBits h2)
  have a : out2=y := (unitRulerPackFields hr y (unitRulerBits old)).1
  have b : out1=x := by
    change unitRulerOld hh out2=x
    rw [a]
    exact (unitRulerPackFields hh x (unitRulerBits h2)).1
  refine ⟨?_,(unitRulerPackFields hr y (unitRulerBits old)).2,?_,?_⟩
  · change unitRulerOld hd out1=w
    rw [b]
    exact (unitRulerPackFields hd w (unitRulerBits h1)).1
  · rw [a]
    exact (unitRulerPackFields hh x (unitRulerBits h2)).2
  · rw [b]
    exact (unitRulerPackFields hd w (unitRulerBits h1)).2

end TwoTapes.Physical.Preparation
