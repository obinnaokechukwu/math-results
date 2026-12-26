module
public import WindowTexActualRootSelectedPermanentGuideCarrierMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualRootSelectedPermanentPutFieldsMaterial {r perm guides k g : Nat}
    (h0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hr : 0<r)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (w : Fin (2*TexSelectedAllocatorFullA r (TexActualEpochBaseAMaterial perm guides))) (value : Fin k→Fin g×Bool) :
    let out:=texActualRootSelectedPermanentPutMaterial h0 hN hw ha hA hr EP w value
    texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hr EP out=value ∧
    texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hr EG out=texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hr EG w ∧
    texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hr out=
      texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hr w :=by
  intro out
  let old:=texActualRootSelectedDeepAReadMaterial h0 hN hw ha hA hr w
  let v:=texActualEpochPermanentPutMaterial EP old value
  have f:=texActualRootSelectedDeepAReplaceFieldsMaterial h0 hN hw ha hA hr w v
  have deep : texActualRootSelectedDeepAReadMaterial h0 hN hw ha hA hr out=v:=f.1
  have fields:=texActualEpochPermanentPutFieldsMaterial EP EG old value
  unfold texActualRootSelectedPermanentReadMaterial texActualRootSelectedGuideReadMaterial
  rw [deep]
  exact ⟨fields.1,fields.2,f.2⟩

end TwoTapes.Physical.Preparation
