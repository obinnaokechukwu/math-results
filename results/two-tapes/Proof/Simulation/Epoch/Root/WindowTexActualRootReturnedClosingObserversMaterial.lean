module
public import WindowTexActualRootEpochMasterBMaterial
public import WindowTexActualSharedUnitSelectedEndpointObserverMaterial
public import WindowTexActualEpochRootRecordEndSetterMaterial
public import WindowTexActualRootSelectedPermanentGuideCarrierMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The recursion protects the actual deepest A product, hence
both its permanent virtual tuple and independent closing guide
tuple. These are the same actual readers used by closing. -/
theorem texActualRootReturnedDeepAObserversMaterial {perm guides p k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (x y : Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)))
    (held : texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp x=
      texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp y) :
    texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP x=
      texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP y ∧
    texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG x=
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG y :=
  ⟨congrArg (texActualEpochPermanentReadMaterial EP) held,congrArg (texActualEpochGuideReadMaterial EG) held⟩

/-- Actual selected stationary B endpoint observer is exactly
the protected master word and independent tagged RecordEnd.
This is a projection of the receipt's chosen observer, not
an extra assertion of the returned child. -/
theorem texActualRootReturnedStationaryMasterAndEndMaterial {a base p h : Nat}
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hp : 0<p)
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (x y : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (held : texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp h0 hc hb hB hd hh hr hg (some (.inr x))=
      texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp h0 hc hb hB hd hh hr hg (some (.inr y))) :
    texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg x=
      texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg y ∧
    texActualEpochRootRecordEndReadMaterial hd hh hr hg x=texActualEpochRootRecordEndReadMaterial hd hh hr hg y :=by
  change some (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg x,texActualEpochRootRecordEndReadMaterial hd hh hr hg x)=
    some (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg y,texActualEpochRootRecordEndReadMaterial hd hh hr hg y) at held
  have pair:=Option.some.inj held
  exact ⟨congrArg Prod.fst pair,congrArg Prod.snd pair⟩

end TwoTapes.Physical.Preparation
