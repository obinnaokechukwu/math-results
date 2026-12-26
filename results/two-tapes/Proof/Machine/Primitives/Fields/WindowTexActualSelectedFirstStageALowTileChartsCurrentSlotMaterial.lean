module
public import WindowTexActualSelectedFirstStageAReadCoreMaterial
public import WindowTexActualSelectedFirstStageAShortChartsMaterial
import Lean.Elab.Tactic.Omega

/- Current physical slot only: original native body consumes only local slot zero
relative to the attained Aj, not an artificial new full 2^u allocation. -/
@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Only the real painted navigation low chart is consumed by initial
staging. The actual stamped startup producer exports exactly this
chart; the unrelated navigation-high bit is not needed. -/
theorem texActualSelectedFirstStageANavLowTileCurrentSlotMaterial {p a : Nat} (hp : 0<p)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (tape : Int→Fin (2*TexSelectedAllocatorFullA p a)) (Aj : Int)
    (K m _u : Nat) (kp : 8≤K) (mp : 0<m)
    (tileChart : ∀ t<K*m,
      let w:=stationarySlotOld (by decide : 0<2) (tape (Aj+Int.ofNat t))
      let nav:=texSelectedAllocatorNavRead hN hw ha hA hp w
      rulerLowBit (unitRulerBits nav)=decide (t=0)) :
    let read := fun w=>stationaryTaggedSlotOld hp
      (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2) w))
    ∀ z,Aj≤z→z≤Aj+Int.ofNat (4*m)→
      rulerLowBit (unitRulerBits (texActualSelectedFirstStageNavRead hN hw ha hA (read (tape z))))=decide (z=Aj) := by
  intro read z low high
  let i:=(z-Aj).toNat
  have addr : z=Aj+Int.ofNat i := by
    dsimp [i]
    rw [Int.toNat_of_nonneg (by omega : 0≤z-Aj)]
    omega
  have castAddr : z=Aj+(i:Int) := addr
  have castHigh : z≤Aj+((4*m:Nat):Int) := high
  have limit : i≤4*m := by omega
  have room : 4*m<K*m := Nat.mul_lt_mul_of_pos_right (by omega : 4<K) mp
  have within : i<K*m := limit.trans_lt room
  have h:=tileChart i within
  have reads:=texActualSelectedFirstStageAReads hp hN hw ha hA (tape z)
  have eq : texActualSelectedFirstStageNavRead hN hw ha hA (read (tape z))=
      texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (tape z)) := reads.2
  rw [eq,addr,h]
  by_cases zero : i=0
  · have home : Aj+Int.ofNat i=Aj := by simp [zero]
    rw [decide_eq_true zero,decide_eq_true home]
  · have away : Aj+Int.ofNat i≠Aj := by
      change Aj+(i:Int)≠Aj
      omega
    rw [decide_eq_false zero,decide_eq_false away]


/-- Actual shorter two-boundary chart plus the independently painted
navigation low chart; exact three stage predicates. -/
theorem texActualSelectedFirstStageALowTileChartsCurrentSlotMaterial {p a : Nat} (hp : 0<p)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (tape : Int→Fin (2*TexSelectedAllocatorFullA p a)) (Aj : Int)
    (K m _u : Nat) (kp : 8≤K) (mp : 0<m)
    (shortChart : ∀ i<m,let w:=stationarySlotOld (by decide : 0<2) (tape (Aj+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i+1=m))
    (tileChart : ∀ t<K*m,
      let w:=stationarySlotOld (by decide : 0<2) (tape (Aj+Int.ofNat t))
      rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp w))=decide (t=0)) :
    let read := fun w=>stationaryTaggedSlotOld hp
      (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2) w))
    (∀ i<m,rulerLowBit (unitRulerBits (texActualSelectedFirstStageShortRead ha hA
      (read (tape (Aj+Int.ofNat i)))) )=decide (i=0)) ∧
    (∀ i<m,rulerHighBit (unitRulerBits (texActualSelectedFirstStageShortRead ha hA
      (read (tape (Aj+Int.ofNat i)))) )=decide (i+1=m)) ∧
    ∀ z,Aj≤z → z≤Aj+Int.ofNat (4*m) →
      rulerLowBit (unitRulerBits (texActualSelectedFirstStageNavRead hN hw ha hA (read (tape z))))=decide (z=Aj) := by
  intro read
  obtain ⟨low,high⟩:=texActualSelectedFirstStageAShortChartsMaterial hp hN hw ha hA tape Aj m shortChart
  exact ⟨low,high,texActualSelectedFirstStageANavLowTileCurrentSlotMaterial hp hN hw ha hA tape Aj K m _u kp mp tileChart⟩

end TwoTapes.Physical.Preparation
