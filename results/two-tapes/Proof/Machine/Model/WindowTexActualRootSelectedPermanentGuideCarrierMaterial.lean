module
public import WindowTexActualEpochPermanentGuideProductMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Concrete nested full A carrier, read the permanent tuple and
reserved per-track alignment flags from its same protected deepest
word. Each writer uses the actual nested physical replacement. -/
def texActualRootSelectedPermanentReadMaterial {r perm guides k g : Nat}
    (h0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hr : 0<r)
    (EP : Fin perm≃(Fin k→Fin g×Bool))
    (w : Fin (2*TexSelectedAllocatorFullA r (TexActualEpochBaseAMaterial perm guides))) : Fin k→Fin g×Bool :=
  texActualEpochPermanentReadMaterial EP (texActualRootSelectedDeepAReadMaterial h0 hN hw ha hA hr w)

def texActualRootSelectedPermanentPutMaterial {r perm guides k g : Nat}
    (h0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hr : 0<r)
    (EP : Fin perm≃(Fin k→Fin g×Bool))
    (w : Fin (2*TexSelectedAllocatorFullA r (TexActualEpochBaseAMaterial perm guides))) (value : Fin k→Fin g×Bool) : Fin (2*TexSelectedAllocatorFullA r (TexActualEpochBaseAMaterial perm guides)) :=
  texActualRootSelectedDeepAReplaceMaterial h0 hN hw ha hA hr w
    (texActualEpochPermanentPutMaterial EP (texActualRootSelectedDeepAReadMaterial h0 hN hw ha hA hr w) value)

def texActualRootSelectedGuideReadMaterial {r perm guides k : Nat}
    (h0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hr : 0<r)
    (EG : Fin guides≃(Fin k→Bool))
    (w : Fin (2*TexSelectedAllocatorFullA r (TexActualEpochBaseAMaterial perm guides))) : Fin k→Bool :=
  texActualEpochGuideReadMaterial EG (texActualRootSelectedDeepAReadMaterial h0 hN hw ha hA hr w)

def texActualRootSelectedGuidePutMaterial {r perm guides k : Nat}
    (h0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hr : 0<r)
    (EG : Fin guides≃(Fin k→Bool))
    (w : Fin (2*TexSelectedAllocatorFullA r (TexActualEpochBaseAMaterial perm guides))) (value : Fin k→Bool) : Fin (2*TexSelectedAllocatorFullA r (TexActualEpochBaseAMaterial perm guides)) :=
  texActualRootSelectedDeepAReplaceMaterial h0 hN hw ha hA hr w
    (texActualEpochGuidePutMaterial EG (texActualRootSelectedDeepAReadMaterial h0 hN hw ha hA hr w) value)

end TwoTapes.Physical.Preparation
