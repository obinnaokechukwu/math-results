module
public import WindowTexOriginalActualSelectedSecondCountMaterial
public import WindowTexFixedActualOriginalSecondDispatcherMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual lower width word is the kept A projection in the
selected second-counter codec. It survives both its actual positive
count and true zero singleton, at the same deterministic cut. -/
theorem texFixedActualSelectedSecondCopyGateWidthHeldMaterial {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (base : Table 116 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (seed : Configuration 116 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (first e : Nat)
    (earlier : ∀ t<first,(run base seed t).state≠114 ∧ (run base seed t).state≠115)
    (ready : (run base seed first).state=(if e=0 then 115 else 114))
    (ownsA ownsB scratchA scratchB countLease : Int→Prop) :
    let D := texFixedActualOriginalSecondDispatcher ha0 hb0 ha hb hA hr hp hB hbody hret base
    let z := run base seed first
    let S := texFixedSecondFirstShortShelf hb hp hB hbody hret
    (∀ i<e,let w:=S (z.tapeB (unaryCountAddress z.headB i))
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧
      unaryShortShelfLast w=decide (i+1=e)) →
    (∀ i<2^e,ownsA (unaryCountAddress z.headA i) ∧ scratchA (unaryCountAddress z.headA i)) →
    (∀ i<2^e,ownsB (unaryCountAddress z.headB i) ∧ scratchB (unaryCountAddress z.headB i)) →
    (∀ i<e,countLease (unaryCountAddress z.headB i)) →
    let ticks := if e=0 then 0 else unaryCountCompleteAt e
    let cut := first+1+ticks
    let R := run D (literalSecondOldCfg seed)
    let x := R cut
    (∀ w,unitRulerOld ha0 (texFixedSecondARead ha hA hr (x.tapeA w))=
      unitRulerOld ha0 (texFixedSecondARead ha hA hr (z.tapeA w))) := by
  intro D z S shelf frameA frameB countGrant ticks cut R x
  let V := texFixedActualSecondRulerView ha0 hb0 ha hb hA hr hp hB hbody hret
  let U := texFixedActualSecondCountCodec ha0 hb0 ha hb hA hr hp hB hbody hret
  let M := texFixedActualSecondRulerMachine ha0 hb0 ha hb hA hr hp hB hbody hret
  let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
  let ab := texFixedSecondLiftBank P (rulerDoubleTable (consumedPackedAB a b ha0 hb0))
  let ba := texFixedSecondLiftBank P (rulerSwapTable (rulerDoubleTable (consumedPackedBA a b ha0 hb0)))
  by_cases zero : e=0
  · have atZero : z.state=115 := ready.trans (ite_eq_left zero)
    obtain ⟨_,_,_,_,heldA,_,_⟩ :=
      texOriginalActualSelectedZeroSecondCountMaterial V M base seed first earlier atZero
    have tick : ticks=0 := ite_eq_left zero
    have actualCut : cut=first+1 := by simp [cut,tick]
    have xeq : x=R (first+1) := congrArg R actualCut
    have tapeAR : (R (first+1)).tapeA=z.tapeA := heldA
    intro w
    rw [xeq,tapeAR]
  · have atPos : z.state=114 := ready.trans (ite_eq_right zero)
    have countHeader : unaryCountHeader U z.tapeB z.headB e := by
      intro i hi
      let w := z.tapeB (unaryCountAddress z.headB i)
      obtain ⟨tok,f,l⟩ :=
        texFixedActualSecondCountReadsShortShelf ha0 hb0 ha hb hA hr hp hB hbody hret w
      obtain ⟨tok',f',l'⟩ := shelf i hi
      exact ⟨tok.trans tok',f.trans f',l.trans l'⟩
    obtain ⟨banks,low,high⟩ := texFixedActualSecondBanksAndCountHold ha0 hb0 ha hb hA hr hp hB hbody hret
    obtain ⟨_,_,_,_,held,_,_⟩ :=
      texOriginalActualSelectedPositiveSecondCountMaterial V ab ba banks base seed first e (Nat.pos_of_ne_zero zero) earlier atPos
        countHeader ownsA ownsB scratchA scratchB countLease frameA frameB countGrant low high
    have tick : ticks=unaryCountCompleteAt e := ite_eq_right zero
    have actualCut : cut=first+1+unaryCountCompleteAt e := by simp [cut,tick]
    have xeq : x=R (first+1+unaryCountCompleteAt e) := congrArg R actualCut
    have custody := held (unaryCountCompleteAt e) (Nat.le_refl _)
    intro w
    rw [xeq]
    exact custody.2.2.1 w

end TwoTapes.Physical.Preparation
