module
public import WindowTexPreparedBankCountView
public import WindowUnaryActualFrameLowHighFromLiteralCount

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The prepared child's A ruler painter uses just its real raw ruler
digit. The parent slot and its header/return encoding are not repainted. -/
def texPreparedActualAFramePainter {a b r p : Nat}
    (ha : 0<a) (_hb : 0<b) (hr : 0<r) (hp : 0<p)
    (hA : 0<ConsumedPackedA a) (hB : 0<ConsumedPackedB b)
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB b))))) :
    UnaryFramePaintCodec (TexPreparedChildA r a) (TexPreparedChildB p (ConsumedPackedB b)) a where
  lowB w := rulerLowBit (unitRulerBits (texPreparedChildRawB hB hp hbody hret w))
  lowA w := rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))
  highA w := rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))
  keepA w := unitRulerOld ha (texPreparedChildRawA hA hr w)
  stampA w low high := texPreparedChildReplaceRawA hA hr w
    (unitRulerPack ha (unitRulerOld ha (texPreparedChildRawA hA hr w)) (rulerTwoBits low high))
  wroteLow := by
    intro w low high
    let body := unitRulerOld ha (texPreparedChildRawA hA hr w)
    let stamped := unitRulerPack ha body (rulerTwoBits low high)
    have raw := (texPreparedChildReplaceRawAFields hA hr w stamped).1
    have written := (unitRulerPackFields ha body (rulerTwoBits low high)).2
    exact (congrArg (fun v => rulerLowBit (unitRulerBits v)) raw).trans
      ((congrArg rulerLowBit written).trans (rulerTwoBitsRead low high).1)
  wroteHigh := by
    intro w low high
    let body := unitRulerOld ha (texPreparedChildRawA hA hr w)
    let stamped := unitRulerPack ha body (rulerTwoBits low high)
    have raw := (texPreparedChildReplaceRawAFields hA hr w stamped).1
    have written := (unitRulerPackFields ha body (rulerTwoBits low high)).2
    exact (congrArg (fun v => rulerHighBit (unitRulerBits v)) raw).trans
      ((congrArg rulerHighBit written).trans (rulerTwoBitsRead low high).2)
  wroteKeep := by
    intro w low high
    let body := unitRulerOld ha (texPreparedChildRawA hA hr w)
    let stamped := unitRulerPack ha body (rulerTwoBits low high)
    have raw := (texPreparedChildReplaceRawAFields hA hr w stamped).1
    exact (congrArg (unitRulerOld ha) raw).trans
      (unitRulerPackFields ha body (rulerTwoBits low high)).1

theorem texPreparedActualAFramePainterMatchesRuler {a b r p : Nat}
    (ha : 0<a) (hb : 0<b) (hr : 0<r) (hp : 0<p)
    (hA : 0<ConsumedPackedA a) (hB : 0<ConsumedPackedB b)
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB b)))))
    (token first last : Fin b → Bool) :
    let C := texPreparedActualAFramePainter ha hb hr hp hA hB hbody hret
    let W := texPreparedBankRulerView hA hr hB hp hbody hret (texConsumedPackedOuterRulerView ha hb token first last)
    C.lowB=W.lowB ∧ C.lowA=W.lowA ∧ C.highA=W.highA := by
  exact ⟨rfl,rfl,rfl⟩

/-- Repainting the child's own raw ruler never overwrites any parent
slot endpoint, staged data, or authored A-header flags. This is a
per-cell write law; it confers no write permission at an address. -/
theorem texPreparedActualAFramePainterKeepsParentFields {a b r p : Nat}
    (ha : 0<a) (hb : 0<b) (hr : 0<r) (hp : 0<p)
    (hA : 0<ConsumedPackedA a) (hB : 0<ConsumedPackedB b)
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB b)))))
    (w : Fin (TexPreparedChildA r a)) (low high : Bool) :
    let C := texPreparedActualAFramePainter ha hb hr hp hA hB hbody hret
    let after := C.stampA w low high
    let oldSlot := stationarySlotOld (by decide : 0<2) w
    let newSlot := stationarySlotOld (by decide : 0<2) after
    stationarySlotPayload (by decide : 0<2) after=stationarySlotPayload (by decide : 0<2) w ∧
    stationaryTaggedSlotLast newSlot=stationaryTaggedSlotLast oldSlot ∧
    stationaryTaggedSlotData hr newSlot=stationaryTaggedSlotData hr oldSlot ∧
    texHeaderFlags hA (stationaryTaggedSlotOld hr newSlot)=texHeaderFlags hA (stationaryTaggedSlotOld hr oldSlot) ∧
    unitRulerBits (stationaryTaggedSlotOld hr newSlot)=unitRulerBits (stationaryTaggedSlotOld hr oldSlot) ∧
    C.keepA after=C.keepA w := by
  intro C after oldSlot newSlot
  let stamp := unitRulerPack ha (unitRulerOld ha (texPreparedChildRawA hA hr w)) (rulerTwoBits low high)
  obtain ⟨_,lowSlot,lastSlot,dataSlot,flags,header⟩ := texPreparedChildReplaceRawAFields hA hr w stamp
  exact ⟨lowSlot,lastSlot,dataSlot,flags,header,C.wroteKeep w low high⟩

end TwoTapes.Physical.Preparation
