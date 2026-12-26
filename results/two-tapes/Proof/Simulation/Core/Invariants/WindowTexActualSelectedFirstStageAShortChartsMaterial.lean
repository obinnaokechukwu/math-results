module
public import WindowPhysicalUnitRulerCodec
public import WindowTexActualSelectedFirstStageAReadCoreMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The exact original physical shorter ruler chart, held under the
actual selected staging reader. No navigation-low equivalence is
assumed. -/
theorem texActualSelectedFirstStageAShortChartsMaterial {p a : Nat} (hp : 0<p)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (tape : Int→Fin (2*TexSelectedAllocatorFullA p a)) (Aj : Int)
    (m : Nat)
    (shortChart : ∀ i<m,let w:=stationarySlotOld (by decide : 0<2) (tape (Aj+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i+1=m)) :
    let read := fun w=>stationaryTaggedSlotOld hp
      (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2) w))
    (∀ i<m,rulerLowBit (unitRulerBits (texActualSelectedFirstStageShortRead ha hA
      (read (tape (Aj+Int.ofNat i)))) )=decide (i=0)) ∧
    (∀ i<m,rulerHighBit (unitRulerBits (texActualSelectedFirstStageShortRead ha hA
      (read (tape (Aj+Int.ofNat i)))) )=decide (i+1=m)) := by
  intro read
  refine ⟨?_,?_⟩
  · intro i hi
    have reads:=texActualSelectedFirstStageAReads hp hN hw ha hA (tape (Aj+Int.ofNat i))
    have h : texActualSelectedFirstStageShortRead ha hA (read (tape (Aj+Int.ofNat i)))=
        texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) (tape (Aj+Int.ofNat i))) := reads.1
    rw [h]
    exact (shortChart i hi).1
  · intro i hi
    have reads:=texActualSelectedFirstStageAReads hp hN hw ha hA (tape (Aj+Int.ofNat i))
    have h : texActualSelectedFirstStageShortRead ha hA (read (tape (Aj+Int.ofNat i)))=
        texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) (tape (Aj+Int.ofNat i))) := reads.1
    rw [h]
    exact (shortChart i hi).2
end TwoTapes.Physical.Preparation
