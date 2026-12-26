module
public import WindowPhysicalUnitRulerCodec
public import WindowTexActualSelectedAllocatorNavA
public import WindowUnaryStationarySlotPayloadCodec

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal selected A painted navigation digits, distinct from the
outer edge plane and preserved deepest word. -/
def texActualFirstReturnSelectedANavWordMaterial {r a : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (2*TexSelectedAllocatorFullA r a)) : Fin (ConsumedPackedB a) :=
  texSelectedAllocatorNavRead (r:=r) (a:=a) hN hw ha hA hr
    (stationarySlotOld (p:=2) (h:=TexSelectedAllocatorFullA r a) (by decide) w)

def texActualFirstReturnSelectedANavBitsMaterial {r a : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (2*TexSelectedAllocatorFullA r a)) : Fin 4 :=
  unitRulerBits (b:=UnitRulerB a) (texActualFirstReturnSelectedANavWordMaterial (r:=r) (a:=a) hN hw ha hA hr w)

end TwoTapes.Physical.Preparation
