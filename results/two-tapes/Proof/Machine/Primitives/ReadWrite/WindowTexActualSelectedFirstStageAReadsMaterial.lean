module
public import WindowPhysicalUnitRulerCodec
public import WindowTexActualSelectedFirstStageCarrierMaterial
public import WindowTexActualSelectedFirstStageAShortChartsMaterial
public import WindowTexActualSelectedFirstStageANavChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Bind the actual tiled navigation and short readouts of the
already selected physical startup. A real manuscript K≥8, m>0
puts the whole 4m+1 record strictly inside the first selected slot;
the short low bit is never substituted for the slot low bit. -/
theorem texActualSelectedFirstStageACharts {p a : Nat} (hp : 0<p)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (tape : Int→Fin (2*TexSelectedAllocatorFullA p a)) (Aj : Int)
    (K m u : Nat) (kp : 8≤K) (mp : 0<m)
    (shortChart : ∀ i<m,let w:=stationarySlotOld (by decide : 0<2) (tape (Aj+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i+1=m))
    (tileChart : ∀ j<2^u,∀ t<K*m,
      let w:=stationarySlotOld (by decide : 0<2) (tape (Aj+Int.ofNat (j*(K*m)+t)))
      let nav:=texSelectedAllocatorNavRead hN hw ha hA hp w
      rulerLowBit (unitRulerBits nav)=decide (t=0) ∧
      rulerHighBit (unitRulerBits nav)=decide (t+1=K*m)) :
    let read := fun w=>stationaryTaggedSlotOld hp
      (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2) w))
    (∀ i<m,rulerLowBit (unitRulerBits (texActualSelectedFirstStageShortRead ha hA
      (read (tape (Aj+Int.ofNat i)))) )=decide (i=0)) ∧
    (∀ i<m,rulerHighBit (unitRulerBits (texActualSelectedFirstStageShortRead ha hA
      (read (tape (Aj+Int.ofNat i)))) )=decide (i+1=m)) ∧
    ∀ z,Aj≤z→z≤Aj+Int.ofNat (4*m)→
      rulerLowBit (unitRulerBits (texActualSelectedFirstStageNavRead hN hw ha hA (read (tape z))))=decide (z=Aj) := by
  intro read
  obtain ⟨low,high⟩:=texActualSelectedFirstStageAShortChartsMaterial hp hN hw ha hA tape Aj m shortChart
  exact ⟨low,high,texActualSelectedFirstStageANavChartMaterial hp hN hw ha hA tape Aj K m u kp mp tileChart⟩

end TwoTapes.Physical.Preparation
