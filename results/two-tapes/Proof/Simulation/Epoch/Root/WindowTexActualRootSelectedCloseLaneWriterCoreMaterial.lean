module
public import WindowTexActualRootSelectedPermanentPutFieldsMaterial
public import WindowTexActualSharedUnitRawSetterMaterial
public import WindowTexActualEpochRecordLeftGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual copyback writer of one permanent virtual track.
The source is the real shared B record column. All other
permanent virtual fields and independent epoch alignment
guides are retained in the actual selected packed A word. -/
def texActualRootSelectedCloseLanePutMaterial {perm guides p b h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (E : Fin p≃(Fin k→Fin g×Bool)) (lane : Fin k)
    (x : Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)))
    (y : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) :
    Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) :=
  let old:=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP x
  let value:=texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E y lane
  texActualRootSelectedPermanentPutMaterial ha0 hN hw ha hA hp EP x (fun j=>if j=lane then value else old j)

end TwoTapes.Physical.Preparation
