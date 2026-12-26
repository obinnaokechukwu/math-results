module
public import WindowTexActualSelectedFirstStageAReadCoreMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual original endpoint view only reorders existing physical
words. The stage's measured old-word equality therefore preserves
the selected original short and navigation readers, including the
true classifier input; neither is reconstructed from a branch code. -/
theorem texActualSelectedFirstStageHeldRawAReadersMaterial {p a : Nat}
    (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (before after : Fin (2*TexSelectedAllocatorFullA p a))
    (held : stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld
      (texOriginalDirectActualAFieldOrder
        (h:=TexChildHeaderAlphabet (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))) hp after))=
      stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld
      (texOriginalDirectActualAFieldOrder
        (h:=TexChildHeaderAlphabet (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))) hp before))) :
    let old:=stationarySlotOld (by decide : 0<2) before
    let new:=stationarySlotOld (by decide : 0<2) after
    texFixedSecondARead ha hA hp new=texFixedSecondARead ha hA hp old ∧
      texSelectedAllocatorNavRead hN hw ha hA hp new=texSelectedAllocatorNavRead hN hw ha hA hp old := by
  intro old new
  let view:=texOriginalDirectActualAFieldOrder
    (h:=TexChildHeaderAlphabet (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))) hp
  have viewOld (w : Fin (2*TexSelectedAllocatorFullA p a)) :
      texOriginalDirectEndpointOld (view w)=
      texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2) w) :=
    stationarySlotOld_word (by decide : 0<2) _ _
  have h : stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (view after))=
      stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (view before)) := held
  rw [viewOld after,viewOld before] at h
  have oldRead:=texActualSelectedFirstStageAReads hp hN hw ha hA before
  have newRead:=texActualSelectedFirstStageAReads hp hN hw ha hA after
  exact ⟨newRead.1.symm.trans ((congrArg (texActualSelectedFirstStageShortRead ha hA) h).trans oldRead.1),
    newRead.2.symm.trans ((congrArg (texActualSelectedFirstStageNavRead hN hw ha hA) h).trans oldRead.2)⟩

/-- Actual selected short-high decision input after the measured
stage. The measured physical endpoint must be at Aj; only the
prior raw shorter ruler chart and the actual stage old field
invariant are consumed. -/
theorem texActualSelectedFirstStageChoiceChartMaterial {p a : Nat}
    (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (before after : Int→Fin (2*TexSelectedAllocatorFullA p a)) (Aj : Int) (m : Nat)
    (held : ∀ z,stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld
      (texOriginalDirectActualAFieldOrder
        (h:=TexChildHeaderAlphabet (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))) hp (after z)))=
      stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld
      (texOriginalDirectActualAFieldOrder
        (h:=TexChildHeaderAlphabet (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))) hp (before z))))
    (chart : ∀ i<m,rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
      (stationarySlotOld (by decide : 0<2) (before (Aj+Int.ofNat i)))))=decide (i+1=m)) :
    ∀ i<m,rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
      (stationarySlotOld (by decide : 0<2) (after (Aj+Int.ofNat i)))))=decide (i+1=m) := by
  intro i cap
  let z:=Aj+Int.ofNat i
  have reads:=texActualSelectedFirstStageHeldRawAReadersMaterial hp hN hw ha hA
    (before z) (after z) (held z)
  exact (congrArg (fun w=>rulerHighBit (unitRulerBits w)) reads.1).trans (chart i cap)

end TwoTapes.Physical.Preparation
