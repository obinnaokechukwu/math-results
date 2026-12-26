module
public import WindowTexActualRootSelectedPermanentGuideFieldsMaterial
public import WindowTexActualSharedUnitRawSetterMaterial
public import WindowTexActualEpochRecordLeftGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Write back the one accepted unit round's real B record to the
permanent A tuple. Only the chosen permanent component changes;
the product's independent epoch guides and every upper A field
are retained by the native selected permanent writer. -/
def texActualEpochUnitRootCloseProductColumnPutMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k → Fin g×Bool)) (E : Fin p≃(Fin k → Fin g×Bool))
    (x : Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)))
    (y : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base))) :
    Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) :=
  texActualRootSelectedPermanentPutMaterial ha0 hN hw ha hA hp EP x
    (fun j=>texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E y j)

theorem texActualEpochUnitRootCloseProductColumnFieldsMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k → Fin g×Bool)) (EG : Fin guides≃(Fin k → Bool)) (E : Fin p≃(Fin k → Fin g×Bool))
    (x : Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)))
    (y : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base))) :
    let out:=texActualEpochUnitRootCloseProductColumnPutMaterial ha0 hN hw ha hA hp hd hh hr hg EP E x y
    let readA:=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
    let guideA:=texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG
    let readB:=texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E
    (∀ j,readA out j=readB y j) ∧ guideA out=guideA x :=by
  intro out readA guideA readB
  have fields:=texActualRootSelectedPermanentPutFieldsMaterial ha0 hN hw ha hA hp EP EG x (fun j=>readB y j)
  exact ⟨congrFun fields.1,fields.2.1⟩

end TwoTapes.Physical.Preparation
