module
public import WindowTexActualFullStartupNavLowAtObservedStopMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Compact raw physical evidence only: actual old full startup first
stop, exact reached A old word equality, and true first reset ruler
and outer edge. No future run or independently chosen physical tape. -/
def TexActualCueRawStopAndResetEvidenceMaterial {n a p B : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (T : Table n (2*TexSelectedAllocatorFullA p a) B)
    (seed : Configuration n (2*TexSelectedAllocatorFullA p a) B) (stop : Fin n)
    (A1 : Int) (width : Nat)
    (reached reset : Int→Fin (2*TexSelectedAllocatorFullA p a)) : Prop :=
  (∃ time : Nat,
    (∀ t<time,(run T seed t).state≠stop) ∧ (run T seed time).state=stop ∧
    ∀ z,stationarySlotOld (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide : 0<2) (reached z)=
      stationarySlotOld (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide : 0<2) ((run T seed time).tapeA z)) ∧
  (∀ i<width,let w:=reset (A1+Int.ofNat i)
    rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))=decide (i=0) ∧
    stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide : 0<2) w=
      (if i+1=width then (1:Fin 2) else 0))

end TwoTapes.Physical.Preparation
