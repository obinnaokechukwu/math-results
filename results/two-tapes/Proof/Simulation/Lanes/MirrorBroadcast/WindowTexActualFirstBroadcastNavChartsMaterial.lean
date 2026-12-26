module
public import WindowTexActualFirstBroadcastSentinelChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Selected broadcast navigation from genuine earlier physical charts:
the reset reauthored first slot, all later nav words are inherited
from actual clean startup, and Reflect36 preserves the raw inner A.
These are the real origin and high observations needed for paid
broadcast and cursor renewal, not a second endpoint selection. -/
theorem texActualFirstBroadcastNavChartsMaterial {a p : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (A1 : Int) (width N : Nat) (wp : 0<width)
    (startup reset mirror reflected : Int→Fin (TexActualSuccessShiftA p a))
    (startupHigh : ∀ j<N+2,∀ i<width,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (startup (A1+Int.ofNat (j*width+i)))))=decide (i+1=width))
    (startupOrigin : ∀ i<(N+2)*width,
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (startup (A1+Int.ofNat i))=decide (i=0))
    (resetChart : ∀ i<width,let w:=reset (A1+Int.ofNat i)
      rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))=decide (i+1=width) ∧
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp w=decide (i=0))
    (mirrorNav : ∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (mirror z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (reset z))
    (reflectRaw : ∀ z,stationarySlotOld (by decide : 0<2) (reflected z)=
      stationarySlotOld (by decide : 0<2) (mirror z))
    (laterNav : ∀ z,A1+Int.ofNat width≤z →
      texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (startup z)) :
    (∀ j<N,∀ i<width,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected (A1+Int.ofNat width+Int.ofNat (j*width+i)))))=decide (i+1=width)) ∧
    (∀ i≤(N+1)*width,texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (reflected (A1+Int.ofNat i))=decide (i=0)) ∧
    (∀ i<width,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected (A1+Int.ofNat i))))=decide (i+1=width)) := by
  have firstNav (z : Int) : texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (reset z) := by
    have h : texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (mirror z) := by
      unfold texActualMovingStageNavReadMaterial
      rw [reflectRaw]
    exact h.trans (mirrorNav z)
  refine ⟨?_,?_,?_⟩
  · intro j hj i hi
    let z:=A1+Int.ofNat width+Int.ofNat (j*width+i)
    have later : A1+Int.ofNat width≤z := by
      have nn : (0:Int)≤Int.ofNat (j*width+i) := Int.ofNat_le.mpr (Nat.zero_le _)
      have h := Int.add_le_add_left nn (A1+Int.ofNat width)
      rw [Int.add_zero] at h
      exact h
    have address : z=A1+Int.ofNat ((j+1)*width+i) := by
      dsimp [z]
      rw [Int.add_mul,Int.one_mul]
      omega
    change rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected z)))=_
    rw [laterNav z later,address]
    exact startupHigh (j+1) (by omega) i hi
  · intro i hi
    let z:=A1+Int.ofNat i
    change texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (reflected z)=_
    by_cases first : i<width
    · unfold texActualRetainedOriginReadMaterial
      rw [firstNav z]
      exact (resetChart i first).2
    · have later : A1+Int.ofNat width≤z := by dsimp [z]; omega
      have bound : i<(N+2)*width := by
        have eq : (N+2)*width=(N+1)*width+width := by rw [show N+2=N+1+1 by omega,Nat.succ_mul]
        omega
      unfold texActualRetainedOriginReadMaterial
      rw [laterNav z later]
      exact startupOrigin i bound
  · intro i hi
    rw [firstNav (A1+Int.ofNat i)]
    exact (resetChart i hi).1

end TwoTapes.Physical.Preparation
