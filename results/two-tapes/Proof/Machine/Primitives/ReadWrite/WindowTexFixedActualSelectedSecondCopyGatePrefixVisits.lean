module
public import WindowTexFixedActualSelectedSecondCopyGateFromCorrectedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every actually reached selected second-count visit. The positive
branch uses the existing native index trace, and the zero branch
is the genuine paid stationary singleton row. -/
theorem texFixedActualSelectedSecondCopyGatePrefixVisits {a b r p : Nat}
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
    let _V := texFixedActualSecondRulerView ha0 hb0 ha hb hA hr hp hB hbody hret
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
    ∀ t, first≤t → t≤cut → ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro V D z S shelf frameA frameB countGrant ticks cut R
  let U := texFixedActualSecondCountCodec ha0 hb0 ha hb hA hr hp hB hbody hret
  let M := texFixedActualSecondRulerMachine ha0 hb0 ha hb hA hr hp hB hbody hret
  let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
  let ab := texFixedSecondLiftBank P (rulerDoubleTable (consumedPackedAB a b ha0 hb0))
  let ba := texFixedSecondLiftBank P (rulerSwapTable (rulerDoubleTable (consumedPackedBA a b ha0 hb0)))
  have countHeader : unaryCountHeader U z.tapeB z.headB e := by
    intro i hi
    let w := z.tapeB (unaryCountAddress z.headB i)
    obtain ⟨tok,f,l⟩ :=
      texFixedActualSecondCountReadsShortShelf ha0 hb0 ha hb hA hr hp hB hbody hret w
    obtain ⟨tok',f',l'⟩ := shelf i hi
    exact ⟨tok.trans tok',f.trans f',l.trans l'⟩
  have aRead : ownsA z.headA := by simpa [unaryCountAddress] using (frameA 0 (Nat.two_pow_pos e)).1
  have bRead : ownsB z.headB := by simpa [unaryCountAddress] using (frameB 0 (Nat.two_pow_pos e)).1
  intro t ht hcut
  by_cases startDate : t=first
  · subst t
    have same : R first=literalSecondOldCfg z :=
      texOriginalSecondDispatcherWordRefinementPrefix U.singleB base M seed first earlier first (Nat.le_refl _)
    rw [same]
    exact ⟨aRead,bRead⟩
  · by_cases zero : e=0
    · have atZero : z.state=115 := ready.trans (ite_eq_left zero)
      have tick : ticks=0 := ite_eq_left zero
      have actualCut : cut=first+1 := by simp [cut,tick]
      have date : t=first+1 := by omega
      have final : R (first+1)=⟨116,z.tapeA,overwrite z.tapeB z.headB (U.singleB (z.tapeB z.headB)),z.headA,z.headB⟩ :=
        texOriginalSecondDispatcherWordRefinementZeroRunMaterial U.singleB base M seed first earlier atZero
      rw [date,final]
      exact ⟨aRead,bRead⟩
    · have pos : 0<e := Nat.pos_of_ne_zero zero
      have atPos : z.state=114 := ready.trans (ite_eq_right zero)
      obtain ⟨banks,low,high⟩ := texFixedActualSecondBanksAndCountHold ha0 hb0 ha hb hA hr hp hB hbody hret
      obtain ⟨_,_,_,_,positions,_,_⟩ :=
        texOriginalActualSelectedPositiveSecondCountMaterial V ab ba banks base seed first e pos earlier atPos
          countHeader ownsA ownsB scratchA scratchB countLease frameA frameB countGrant low high
      have tick : ticks=unaryCountCompleteAt e := ite_eq_right zero
      have actualCut : cut=first+1+unaryCountCompleteAt e := by simp [cut,tick]
      have remBound : t-(first+1)≤unaryCountCompleteAt e := by omega
      have date : first+1+(t-(first+1))=t := by omega
      obtain ⟨⟨ia,hia,eqA⟩,⟨ib,hib,eqB⟩,_,_⟩ := positions (t-(first+1)) remBound
      change (R (first+1+(t-(first+1)))).headA=unaryCountAddress z.headA ia at eqA
      change (R (first+1+(t-(first+1)))).headB=unaryCountAddress z.headB ib at eqB
      rw [date] at eqA eqB
      rw [eqA,eqB]
      exact ⟨(frameA ia hia).1,(frameB ib hib).1⟩

end TwoTapes.Physical.Preparation
