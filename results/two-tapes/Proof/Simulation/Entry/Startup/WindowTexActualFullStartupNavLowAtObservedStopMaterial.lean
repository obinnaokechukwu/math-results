module
public import WindowTexActualSelectedFullStartupNavLowAtKnownStopMaterial
public import WindowTexActualCueNavLowEdgeMirrorChartsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact observed first-stop Nav-low callback on an explicitly
typed raw table and seed. Its proof is supplied by the actual
native known-stop allocator theorem, not by assumed future words. -/
def TexActualFullStartupNavLowAtObservedStopMaterial {n a p B : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (T : Table n (2*TexSelectedAllocatorFullA p a) B)
    (seed : Configuration n (2*TexSelectedAllocatorFullA p a) B) (stop : Fin n)
    (A1 : Int) (slots width : Nat) : Prop :=
  ∀ time : Nat,
    (∀ t<time,(run T seed t).state≠stop) → (run T seed time).state=stop →
    ∀ j<slots,∀ t<width,
      rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp
        (stationarySlotOld (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide : 0<2)
          ((run T seed time).tapeA (A1+Int.ofNat (j*width+t))))))=decide (t=0)

end TwoTapes.Physical.Preparation
