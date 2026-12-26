module
public import WindowPhysicalUnitRulerCodec
public import WindowTexActualSelectedFirstStageCarrierMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Fixed physical short field in the old staged word. -/
def texActualSelectedFirstStageShortRead {a : Nat}
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (w : Fin (2*TexChildHeaderAlphabet (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))))) :
    Fin (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) :=
  unitRulerOld ha (texHeaderBody hA (stationarySlotOld (by decide : 0<2) w))

/-- Distinct fixed selected allocated-slot navigation word, beneath
the preserved width field and distinct from the short delimiter. -/
def texActualSelectedFirstStageNavRead {a : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (w : Fin (2*TexChildHeaderAlphabet (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))))) :
    Fin (ConsumedPackedB a) :=
  unitRulerOld hN (unitRulerOld hw (texActualSelectedFirstStageShortRead ha hA w))

theorem texActualSelectedFirstStageAReads {p a : Nat} (hp : 0<p)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (w : Fin (2*TexSelectedAllocatorFullA p a)) :
    let x:=stationarySlotOld (by decide : 0<2) w
    let old:=stationaryTaggedSlotOld hp
      (texOriginalDirectOldAFieldOrder hp x)
    texActualSelectedFirstStageShortRead ha hA old=texFixedSecondARead ha hA hp x ∧
    texActualSelectedFirstStageNavRead hN hw ha hA old=texSelectedAllocatorNavRead hN hw ha hA hp x := by
  intro x old
  have header : stationarySlotOld (by decide : 0<2) old=
      stationaryTaggedSlotOld hp (stationarySlotOld (by decide : 0<2) x) :=
    texActualSelectedFirstStageHeaderWord hp x
  have equality : texActualSelectedFirstStageShortRead ha hA old=texFixedSecondARead ha hA hp x :=
    congrArg (fun u=>unitRulerOld ha (texHeaderBody hA u)) header
  exact ⟨equality,congrArg (fun v=>unitRulerOld hN (unitRulerOld hw v)) equality⟩

end TwoTapes.Physical.Preparation
