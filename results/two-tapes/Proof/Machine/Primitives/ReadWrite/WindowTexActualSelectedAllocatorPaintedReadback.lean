module
public import WindowTexActualSelectedAllocatorAtArithmeticSeed
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Read the actual measured slot paint back through the selected
raw current navigation author. Both component edges and A1 are
derived from the recorded real physical word, independently of
the protected raw A fields. -/
theorem texActualSelectedAllocatorPaintedReadback {q a b r : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (K m slots : Nat)
    (seed : Configuration 6 (TexSelectedAllocatorFullA r a) b)
    (x : Configuration q (TexSelectedAllocatorFullA r a) b)
    (painted : TexFrameSlotsActualPaintedGuides K m
      (texSelectedAllocatorNavPut ha0 hN hw ha hA hr true)
      (texSelectedAllocatorNavPut ha0 hN hw ha hA hr false) seed slots x) :
    let read:=texSelectedAllocatorNavRead hN hw ha hA hr
    ∀ i<slots,∀ t<K*m,
      let z:=seed.headA+Int.ofNat (i*(K*m)+t)
      let w:=x.tapeA z
      let old:=seed.tapeA z
      rulerLowBit (unitRulerBits (read w))=decide (t=0) ∧
      rulerHighBit (unitRulerBits (read w))=decide (t+1=K*m) ∧
      texSelectedAllocatorRawOrigin ha0 (read w)=(decide (i=0)&&decide (t=0)) ∧
      consumedPackedKeepB ha0 (read w)=consumedPackedKeepB ha0 (read old) ∧
      unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr w)=unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr old) ∧
      unitRulerBits (texFixedSecondARead ha hA hr w)=unitRulerBits (texFixedSecondARead ha hA hr old) ∧
      unitRulerBits (texPreparedChildRawA hA hr w)=unitRulerBits (texPreparedChildRawA hA hr old) ∧
      texSelectedAllocatorAOuter hA hr w=texSelectedAllocatorAOuter hA hr old := by
  intro read i hi t ht z w old
  have raw : w=(if i=0 then texSelectedAllocatorNavPut ha0 hN hw ha hA hr true
      else texSelectedAllocatorNavPut ha0 hN hw ha hA hr false) old (decide (t=0)) (decide (t+1=K*m)) :=
    painted i hi t ht
  have selected : w=texSelectedAllocatorNavPut ha0 hN hw ha hA hr (decide (i=0)) old
      (decide (t=0)) (decide (t+1=K*m)) := by
    by_cases first : i=0
    · have bit : decide (i=0)=true := decide_eq_true first
      rw [raw,ite_eq_left first,bit]
    · have bit : decide (i=0)=false := decide_eq_false first
      rw [raw,ite_eq_right first,bit]
  obtain ⟨data,bits,origin,width,second,long,outer⟩ :=
    texSelectedAllocatorNavPutFields ha0 hN hw ha hA hr (decide (i=0)) old (decide (t=0)) (decide (t+1=K*m))
  rw [←selected] at data bits origin width second long outer
  obtain ⟨low,high⟩ := rulerTwoBitsRead (decide (t=0)) (decide (t+1=K*m))
  exact ⟨(congrArg rulerLowBit bits).trans low,(congrArg rulerHighBit bits).trans high,origin,data,width,second,long,outer⟩

end TwoTapes.Physical.Preparation
