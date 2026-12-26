module
public import WindowTexSelectedStartupDeepCountFields
public import WindowTexActualSelectedAllocatorNavA

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Replace exactly the permanent deepest A word in the current
selected full carrier, retaining the literal raw origin/slot,
width, short and long ruler fields and all outer A metadata.
This is a real finite word, not an auxiliary alphabet allocated
after entering a frame. -/
def texActualRootSelectedDeepAReplaceMaterial {r a : Nat} (h0 : 0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (2*TexSelectedAllocatorFullA r a)) (v : Fin a) : Fin (2*TexSelectedAllocatorFullA r a) :=
  let two : 0<2:=by decide
  let raw:=stationarySlotOld two w
  let nav:=texSelectedAllocatorNavRead hN hw ha hA hr raw
  let mid:=consumedPackedInner h0 nav
  let nextMid:=unitRulerPack h0 v (unitRulerBits mid)
  let nextNav:=unitRulerPack (consumedInnerPositive a h0) nextMid (unitRulerBits nav)
  stationarySlotWord (stationarySlotPayload two w) (texSelectedAllocatorNavReplace hN hw ha hA hr raw nextNav)

def texActualRootSelectedDeepAReadMaterial {r a : Nat} (h0 : 0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (2*TexSelectedAllocatorFullA r a)) : Fin a :=
  texSelectedStartupDeepA h0 hN hw ha hA hr (stationarySlotOld (by decide : 0<2) w)

def texActualRootSelectedDeepAOtherMaterial {r a : Nat} (h0 : 0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (2*TexSelectedAllocatorFullA r a)) :=
  let two : 0<2:=by decide
  let raw:=stationarySlotOld two w
  let nav:=texSelectedAllocatorNavRead hN hw ha hA hr raw
  (stationarySlotPayload two w,unitRulerBits nav,unitRulerBits (consumedPackedInner h0 nav),
    unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr raw),
    unitRulerBits (texFixedSecondARead ha hA hr raw),
    unitRulerBits (texPreparedChildRawA hA hr raw),texSelectedAllocatorAOuter hA hr raw)

theorem texActualRootSelectedDeepAReplaceFieldsMaterial {r a : Nat} (h0 : 0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (2*TexSelectedAllocatorFullA r a)) (v : Fin a) :
    let out:=texActualRootSelectedDeepAReplaceMaterial h0 hN hw ha hA hr w v
    texActualRootSelectedDeepAReadMaterial h0 hN hw ha hA hr out=v ∧
    texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hr out=
      texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hr w := by
  intro out
  let two : 0<2:=by decide
  let raw:=stationarySlotOld two w
  let nav:=texSelectedAllocatorNavRead hN hw ha hA hr raw
  let mid:=consumedPackedInner h0 nav
  let nextMid:=unitRulerPack h0 v (unitRulerBits mid)
  let nextNav:=unitRulerPack (consumedInnerPositive a h0) nextMid (unitRulerBits nav)
  let changed:=texSelectedAllocatorNavReplace hN hw ha hA hr raw nextNav
  have rawEq : stationarySlotOld two out=changed:=stationarySlotOld_word two _ _
  have outer : stationarySlotPayload two out=stationarySlotPayload two w:=stationarySlotPayload_word two _ _
  have fields:=texSelectedAllocatorNavReplaceFields hN hw ha hA hr raw nextNav
  have navEq : texSelectedAllocatorNavRead hN hw ha hA hr changed=nextNav:=fields.1
  have midEq : consumedPackedInner h0 nextNav=nextMid :=
    (unitRulerPackFields (consumedInnerPositive a h0) nextMid (unitRulerBits nav)).1
  have bottomEq : unitRulerOld h0 nextMid=v:=(unitRulerPackFields h0 v (unitRulerBits mid)).1
  have navBits : unitRulerBits nextNav=unitRulerBits nav :=
    (unitRulerPackFields (consumedInnerPositive a h0) nextMid (unitRulerBits nav)).2
  have midBits : unitRulerBits nextMid=unitRulerBits mid :=
    (unitRulerPackFields h0 v (unitRulerBits mid)).2
  constructor
  · change consumedPackedKeepB h0 (texSelectedAllocatorNavRead hN hw ha hA hr (stationarySlotOld two out))=v
    rw [rawEq,navEq]
    change unitRulerOld h0 (consumedPackedInner h0 nextNav)=v
    rw [midEq,bottomEq]
  · change (stationarySlotPayload two out,unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hr (stationarySlotOld two out)),
      unitRulerBits (consumedPackedInner h0 (texSelectedAllocatorNavRead hN hw ha hA hr (stationarySlotOld two out))),
      unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr (stationarySlotOld two out)),
      unitRulerBits (texFixedSecondARead ha hA hr (stationarySlotOld two out)),
      unitRulerBits (texPreparedChildRawA hA hr (stationarySlotOld two out)),texSelectedAllocatorAOuter hA hr (stationarySlotOld two out))=
      (stationarySlotPayload two w,unitRulerBits nav,unitRulerBits mid,
        unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr raw),
        unitRulerBits (texFixedSecondARead ha hA hr raw),unitRulerBits (texPreparedChildRawA hA hr raw),
        texSelectedAllocatorAOuter hA hr raw)
    rw [outer,rawEq,navEq,navBits,midEq,midBits,fields.2.1,fields.2.2.1,fields.2.2.2.1,fields.2.2.2.2]

end TwoTapes.Physical.Preparation
