module
public import WindowPhysicalUnitRulerCodec
public import WindowTexActualSelectedFirstStageAReadCoreMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The real selected tiled allocated-slot low is the original
first slot origin on the bounded four-short-ruler staging strip,
distinct from the actual short-low delimiter. -/
theorem texActualSelectedFirstStageANavChartMaterial {p a : Nat} (hp : 0<p)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (tape : Int→Fin (2*TexSelectedAllocatorFullA p a)) (Aj : Int)
    (K m u : Nat) (kp : 8≤K) (mp : 0<m)
    (tileChart : ∀ j<2^u,∀ t<K*m,
      let w:=stationarySlotOld (by decide : 0<2) (tape (Aj+Int.ofNat (j*(K*m)+t)))
      let nav:=texSelectedAllocatorNavRead hN hw ha hA hp w
      rulerLowBit (unitRulerBits nav)=decide (t=0) ∧
      rulerHighBit (unitRulerBits nav)=decide (t+1=K*m)) :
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
  have h:=tileChart 0 (Nat.two_pow_pos _) i within
  simp only [Nat.zero_mul,Nat.zero_add] at h
  have reads:=texActualSelectedFirstStageAReads hp hN hw ha hA (tape z)
  have eq : texActualSelectedFirstStageNavRead hN hw ha hA (read (tape z))=
      texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (tape z)) := reads.2
  rw [eq,addr,h.1]
  by_cases zero : i=0
  · have home : Aj+Int.ofNat i=Aj := by simp [zero]
    rw [decide_eq_true zero,decide_eq_true home]
  · have away : Aj+Int.ofNat i≠Aj := by
      change Aj+(i:Int)≠Aj
      omega
    rw [decide_eq_false zero,decide_eq_false away]

end TwoTapes.Physical.Preparation
