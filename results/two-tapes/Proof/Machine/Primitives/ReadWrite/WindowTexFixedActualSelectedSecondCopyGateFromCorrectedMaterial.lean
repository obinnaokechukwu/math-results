module
public import WindowTexOriginalActualSelectedSecondCountMaterial
public import WindowTexFixedActualSecondRulerStaticObserversMaterial
public import WindowTexFixedActualOriginalSecondDispatcherMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Specialize the actual counted positive/zero branches to the
fixed selected physical codec. The original long A ruler and packed
original B header flags survive the actual counted rows. The returned
copy gate is the first physical gate, not a prescribed future state. -/
theorem texFixedActualSelectedSecondCopyGateFromCorrectedMaterial {a b r p : Nat}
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
    let V := texFixedActualSecondRulerView ha0 hb0 ha hb hA hr hp hB hbody hret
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
    (∀ t<cut,¬literalSecondCopyGate (R t).state) ∧ literalSecondCopyGate x.state ∧
    x.headA=z.headA ∧ x.headB=z.headB ∧
    unaryCountRulerPresent V false (2^e) z.headA z.headB x.tapeA x.tapeB ∧
    (∀ w,unitRulerBits (texPreparedChildRawA hA hr (x.tapeA w))=
      unitRulerBits (texPreparedChildRawA hA hr (z.tapeA w))) ∧
    (∀ w,texHeaderFlags hbody (unitRulerOld hret (x.tapeB w))=
      texHeaderFlags hbody (unitRulerOld hret (z.tapeB w))) ∧ ticks≤12*2^e := by
  intro V D z S shelf frameA frameB countGrant ticks cut R x
  let U := texFixedActualSecondCountCodec ha0 hb0 ha hb hA hr hp hB hbody hret
  let M := texFixedActualSecondRulerMachine ha0 hb0 ha hb hA hr hp hB hbody hret
  let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
  let ab := texFixedSecondLiftBank P (rulerDoubleTable (consumedPackedAB a b ha0 hb0))
  let ba := texFixedSecondLiftBank P (rulerSwapTable (rulerDoubleTable (consumedPackedBA a b ha0 hb0)))
  let A := fun w=>unitRulerBits (texPreparedChildRawA hA hr w)
  let B := fun w=>texHeaderFlags hbody (unitRulerOld hret w)
  obtain ⟨singleB,staticRows⟩ :=
    texFixedActualSecondRulerStaticObserversMaterial ha0 hb0 ha hb hA hr hp hB hbody hret
  have countHeader : unaryCountHeader U z.tapeB z.headB e := by
    intro i hi
    let w := z.tapeB (unaryCountAddress z.headB i)
    obtain ⟨tok,f,l⟩ :=
      texFixedActualSecondCountReadsShortShelf ha0 hb0 ha hb hA hr hp hB hbody hret w
    obtain ⟨tok',f',l'⟩ := shelf i hi
    exact ⟨tok.trans tok',f.trans f',l.trans l'⟩
  by_cases zero : e=0
  · have atZero : z.state=115 := ready.trans (ite_eq_left zero)
    obtain ⟨pre,mode,atA,atB,tapeA,_,ruler⟩ :=
      texOriginalActualSelectedZeroSecondCountMaterial V M base seed first earlier atZero
    have tick : ticks=0 := ite_eq_left zero
    have actualCut : cut=first+1 := by simp [cut,tick]
    have xeq : x=R (first+1) := congrArg R actualCut
    have modeR : (R (first+1)).state=116 := mode
    have tapeAR : (R (first+1)).tapeA=z.tapeA := tapeA
    have final : x=⟨116,z.tapeA,overwrite z.tapeB z.headB (U.singleB (z.tapeB z.headB)),z.headA,z.headB⟩ :=
      xeq.trans (texOriginalSecondDispatcherWordRefinementZeroRunMaterial U.singleB base M seed first earlier atZero)
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [actualCut]
      exact pre
    · rw [xeq,modeR]
      exact Or.inl rfl
    · rw [xeq]; exact atA
    · rw [xeq]; exact atB
    · rw [xeq,zero]
      exact ruler
    · intro w
      rw [xeq,tapeAR]
    · intro w
      rw [final]
      change B (overwrite z.tapeB z.headB (U.singleB (z.tapeB z.headB)) w)=B (z.tapeB w)
      by_cases hit : w=z.headB
      · subst w
        rw [overwrite,ite_eq_left rfl]
        exact singleB _
      · rw [overwrite,ite_eq_right hit]
    · rw [tick]
      exact Nat.zero_le _
  · have pos : 0<e := Nat.pos_of_ne_zero zero
    have atPos : z.state=114 := ready.trans (ite_eq_right zero)
    obtain ⟨banks,low,high⟩ := texFixedActualSecondBanksAndCountHold ha0 hb0 ha hb hA hr hp hB hbody hret
    obtain ⟨pre,mode,atA,atB,_,ruler,budget⟩ :=
      texOriginalActualSelectedPositiveSecondCountMaterial V ab ba banks base seed first e pos earlier atPos
        countHeader ownsA ownsB scratchA scratchB countLease frameA frameB countGrant low high
    have tick : ticks=unaryCountCompleteAt e := ite_eq_right zero
    have actualCut : cut=first+1+unaryCountCompleteAt e := by simp [cut,tick]
    have xeq : x=R (first+1+unaryCountCompleteAt e) := congrArg R actualCut
    have modeR : (R (first+1+unaryCountCompleteAt e)).state=literalSecondNewMode 9 := mode
    let localSeed : Configuration 21 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b) :=
      ⟨0,z.tapeA,z.tapeB,z.headA,z.headB⟩
    have replay : x=literalSecondNewCfg (run M localSeed (unaryCountCompleteAt e)) :=
      xeq.trans (texOriginalSecondDispatcherWordRefinementPositiveRunMaterial U.singleB base M seed first earlier atPos _)
    have obs := texActualObserverRowsEveryPrefixMaterial M A B staticRows localSeed (unaryCountCompleteAt e)
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [actualCut]; exact pre
    · rw [xeq,modeR]
      exact Or.inr rfl
    · rw [xeq]; exact atA
    · rw [xeq]; exact atB
    · rw [xeq]; exact ruler
    · intro w
      rw [replay]
      exact obs.1 w
    · intro w
      rw [replay]
      exact obs.2 w
    · rw [tick]; exact budget

end TwoTapes.Physical.Preparation
