module
public import WindowTexFixedBFrameSlotsActualOriginalScaleAllocatorBound
public import WindowTexFixedAllocatorBEnriched
public import WindowTexActualSelectedAllocatorNavA
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texActualSelectedAllocatorCounterZeroForStop (u : Nat) (digits : Nat → Bool)
    (zero : ∀ i<u, digits i=false) : texSlotCounterValue u digits=0 := by
  induction u generalizing digits with
  | zero => rfl
  | succ u ih =>
    have head := zero 0 (Nat.zero_lt_succ _)
    have tail := ih (fun i=>digits (i+1)) (fun i hi=>zero (i+1) (Nat.succ_lt_succ hi))
    simp only [texSlotCounterValue,head,tail,Bool.false_eq_true,ite_false,Nat.mul_zero,Nat.add_zero]

/-- Selected current navigation author and enriched counter lens on the
actual raw carrier; no identity to the historical whole startup bank. -/
theorem texActualSelectedAllocatorCounterAtArithmeticSeedMaterial {a b r p : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (K s : Nat) (positive : 0<s) (kPos : 0<K)
    (seed : Configuration 6 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b)) (counterStart : seed.state=0)
    (B0 : Int) (ownsA ownsB navA scratchB : Int → Prop) :
    let F := texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret
    let putFirst := texSelectedAllocatorNavPut ha0 hN hw ha hA hr true
    let putLater := texSelectedAllocatorNavPut ha0 hN hw ha hA hr false
    let _oldA := texSelectedAllocatorProtectedA ha0 hN hw ha hA hr
    let lo := fun (w : Fin (8*(2*(p*(4*(4*(4*(4*(2*b))))))))) => rulerLowBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) w))
    let hi := fun (w : Fin (8*(2*(p*(4*(4*(4*(4*(2*b))))))))) => rulerHighBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) w))
    let u := texShortScale s
    let m := (2:Nat)^texShortExponent s
    (∀ i<u, F.digit (seed.tapeB (seed.headB+Int.ofNat i))=false) →
    (∀ i<u, let w := seed.tapeB (seed.headB+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) →
    seed.headB+Int.ofNat (u-1)=B0+Int.ofNat (m-1) →
    (∀ i<K*(2^s), ownsA (seed.headA+Int.ofNat i) ∧ navA (seed.headA+Int.ofNat i)) →
    (∀ i<m, ownsB (B0+Int.ofNat i)) →
    (∀ i<u, ownsB (seed.headB+Int.ofNat i) ∧ scratchB (seed.headB+Int.ofNat i)) →
    (∀ i<m, unitRulerBits (texFixedSecondBRead hb hp hB hbody hret (seed.tapeB (B0+Int.ofNat i)))=
      rulerTwoBits (decide (i=0)) (decide (i+1=m))) →
    let T := texFrameSlotsCyclicTable K F putFirst putLater
      (fun w => lo (F.oldWord w)) (fun w => hi (F.oldWord w))
    let paid := (2^u-1)*texFrameSlotsRuntimeMoreTicks K u m+texFrameSlotsRuntimeLastTicks K u m
    let endFrame := run T (texFrameSlotsCounterCfg K 0 seed) paid
    (∀ i<u,let w:=endFrame.tapeB (seed.headB+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (endFrame.tapeB (seed.headB+Int.ofNat i)))=0 := by
  intro F putFirst putLater oldA lo hi u m digits marks aligned frameA shortB arithB shortChart T paid endFrame
  have counterZero := texActualSelectedAllocatorCounterZeroForStop u (fun i=>F.digit (seed.tapeB (seed.headB+Int.ofNat i))) digits
  have keepFirst : ∀ x l h, oldA (putFirst x l h)=oldA x :=
    texSelectedAllocatorProtectedAPut ha0 hN hw ha hA hr true
  have keepLater : ∀ x l h, oldA (putLater x l h)=oldA x :=
    texSelectedAllocatorProtectedAPut ha0 hN hw ha hA hr false
  have ruler : ∀ i<m, let w:=F.oldWord (seed.tapeB (B0+Int.ofNat i))
      lo w=decide (i=0) ∧ hi w=decide (i+1=m) := by
    intro i inside
    let w:=seed.tapeB (B0+Int.ofNat i)
    have p := (texFixedAllocatorLensWithAncestorsReads h0 hc hb hp hB hbody hret w).1
    have q := (texFixedActualAllocatorDecodesBpAndSecondRuler h0 hc hb hp hB hbody hret w).2
    have bits : stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) (F.oldWord w))=
        rulerTwoBits (decide (i=0)) (decide (i+1=m)) := by
      rw [p,q]
      exact shortChart i inside
    change rulerLowBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) (F.oldWord w)))=decide (i=0) ∧
      rulerHighBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) (F.oldWord w)))=decide (i+1=m)
    rw [bits]
    exact rulerTwoBitsRead (decide (i=0)) (decide (i+1=m))
  have uPos : 0<u := Nat.lt_min.mpr ⟨positive,by omega⟩
  have mPos : 0<m := Nat.two_pow_pos _
  obtain ⟨scale,_arithCost⟩:=texLiteralAllocatorWidthTimesSlots s
  have width : (2^u)*(K*m)=K*(2^s) := by
    calc
      (2^u)*(K*m)=K*((2^u)*m) := by ac_rfl
      _=K*(2^s) := congrArg (fun w : Nat=>K*w) scale
  have chartA (i : Nat) (inside : i<(2^u)*(K*m)) : ownsA (seed.headA+Int.ofNat i) ∧ navA (seed.headA+Int.ofNat i) :=
    frameA i (width ▸ inside)
  obtain ⟨_,_,_,_,_,_,_,finalMarks,finalValue⟩:=
    texFrameSlotsActualInitializeRuntimeAllSlots K u m F putFirst putLater lo hi oldA
      keepFirst keepLater seed counterStart counterZero marks uPos mPos kPos B0 aligned
      ownsA ownsB navA scratchB chartA shortB arithB ruler
  exact ⟨finalMarks,finalValue⟩

end TwoTapes.Physical.Preparation
