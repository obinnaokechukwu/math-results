module
public import WindowTexActualRootSelectedDeepAReplaceMaterial
public import WindowUnaryRulerDoubleCore

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The temporary A meter uses the existing selected short ruler
plane. This is scratch A only; the protected B master is the
distinct deepest B base. The permanent×alignment-guide deepest
A word is not changed by this actual ruler setter. -/
def texActualRootScratchRulerReadMaterial {r a : Nat}
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (2*TexSelectedAllocatorFullA r a)) : Fin 4 :=
  unitRulerBits (texFixedSecondARead ha hA hr (stationarySlotOld (by decide : 0<2) w))

def texActualRootScratchRulerPutMaterial {r a : Nat}
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (2*TexSelectedAllocatorFullA r a)) (lo hi : Bool) : Fin (2*TexSelectedAllocatorFullA r a) :=
  let two : 0<2:=by decide
  let raw:=stationarySlotOld two w
  let old:=texFixedSecondARead ha hA hr raw
  let v:=unitRulerPack hw (unitRulerOld hw old) (rulerTwoBits lo hi)
  stationarySlotWord (stationarySlotPayload two w) (texFixedSecondAReplace ha hA hr raw v)

theorem texActualRootScratchRulerPutFieldsMaterial {r a : Nat} (h0 : 0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (2*TexSelectedAllocatorFullA r a)) (lo hi : Bool) :
    let out:=texActualRootScratchRulerPutMaterial hw ha hA hr w lo hi
    texActualRootScratchRulerReadMaterial ha hA hr out=rulerTwoBits lo hi ∧
    texActualRootSelectedDeepAReadMaterial h0 hN hw ha hA hr out=
      texActualRootSelectedDeepAReadMaterial h0 hN hw ha hA hr w :=by
  intro out
  let two : 0<2:=by decide
  let raw:=stationarySlotOld two w
  let old:=texFixedSecondARead ha hA hr raw
  let v:=unitRulerPack hw (unitRulerOld hw old) (rulerTwoBits lo hi)
  let next:=texFixedSecondAReplace ha hA hr raw v
  have rawEq : stationarySlotOld two out=next:=stationarySlotOld_word two _ _
  have readEq : texFixedSecondARead ha hA hr next=v:=texFixedSecondAReplaceRead ha hA hr raw v
  have pair:=unitRulerPackFields hw (unitRulerOld hw old) (rulerTwoBits lo hi)
  have width : texFixedActualOriginalWidthRead hw ha hA hr next=
      texFixedActualOriginalWidthRead hw ha hA hr raw :=by
    change unitRulerOld hw (texFixedSecondARead ha hA hr next)=unitRulerOld hw old
    rw [readEq]
    exact pair.1
  have nav : texSelectedAllocatorNavRead hN hw ha hA hr next=
      texSelectedAllocatorNavRead hN hw ha hA hr raw :=congrArg (unitRulerOld hN) width
  constructor
  · change unitRulerBits (texFixedSecondARead ha hA hr (stationarySlotOld two out))=_
    rw [rawEq,readEq]
    exact pair.2
  · change consumedPackedKeepB h0 (texSelectedAllocatorNavRead hN hw ha hA hr (stationarySlotOld two out))=
      consumedPackedKeepB h0 (texSelectedAllocatorNavRead hN hw ha hA hr raw)
    rw [rawEq,nav]

end TwoTapes.Physical.Preparation
