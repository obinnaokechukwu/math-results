module
public import WindowTexActualSelectedFirstStageAReadCoreMaterial
public import WindowTexSelectedStartupDeepCountFields

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The genuine actual selected inner parent staging view is the native
physical A digit permutation, with the same record factor p. No
mere cardinal cast is used to choose the data or edge field. -/
def texActualFirstReturnSelectedStageAViewMaterial {p a : Nat} (hp : 0<p) :
    Fin (TexSelectedAllocatorFullA p a)≃
      Fin (2*(p*(2*TexChildHeaderAlphabet (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))))) :=
  texOriginalDirectOldAFieldOrder (h:=TexChildHeaderAlphabet (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))) hp

/-- Preservation of the actual compact staging old word preserves
the original selected physical nav word, and therefore the real
allocated slot delimiters, the A1 origin and deepest ancestor.
The temporary record data/inner edge may intentionally change; the external
endpoint plane is held by the genuine outer A-only lift. -/
theorem texActualFirstReturnSelectedStageOldFieldsMaterial {p a : Nat}
    (hp : 0<p) (ha0 : 0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (x y : Fin (2*TexSelectedAllocatorFullA p a))
    (held : stationaryTaggedSlotOld hp (texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp (stationarySlotOld (by decide : 0<2) x))=
      stationaryTaggedSlotOld hp (texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp (stationarySlotOld (by decide : 0<2) y))) :
    texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) x)=
      texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) y) ∧
    texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) x)=
      texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) y) := by
  have xNav:=(texActualSelectedFirstStageAReads hp hN hw ha hA x).2
  have yNav:=(texActualSelectedFirstStageAReads hp hN hw ha hA y).2
  have eq:=congrArg (texActualSelectedFirstStageNavRead hN hw ha hA) held
  have nav := xNav.symm.trans (eq.trans yNav)
  exact ⟨nav,congrArg (consumedPackedKeepB ha0) nav⟩

end TwoTapes.Physical.Preparation
