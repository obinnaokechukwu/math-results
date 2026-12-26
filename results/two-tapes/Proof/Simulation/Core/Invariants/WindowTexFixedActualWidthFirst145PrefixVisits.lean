module
public import WindowTexFixedActualWidthFirst145FromMeasuredCorrectedMaterial
public import WindowTexFixedActualSelectedWidthPrefixVisits
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texActualStartupWidthPrefixRunAdd {n a b : Nat}
    (T : Table n a b) (c : Configuration n a b) (s t : Nat) :
    run T c (s+t)=run T (run T c s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step T (run T c (s+t))=step T (run T (run T c s) t)
    rw [ih]

/-- Exact prefix custody on the one selected expanded width host.
The input prefix proof is the physical old base execution, not a
supplied path of a different controller. -/
theorem texFixedActualWidthFirst145PrefixVisits {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r) (hp : 0<p)
    (hs : 0<UnaryShortShelfB (ConsumedPackedB b))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (base : Table 116 (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedSecondFullB p b))
    (seed : Configuration 116 (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedSecondFullB p b))
    (k first s e L : Nat) (strict : e<s) (fit : 2^e≤L)
    (earlier : ∀ t<first,(run base seed t).state≠114 ∧ (run base seed t).state≠115)
    (ready : (run base seed first).state=(if e=0 then 115 else 114))
    (ownsA ownsB scratchA scratchB countLease stage : Int→Prop) :
    let z := run base seed first
    let raw := packedUnaryCount (ConsumedPackedA (UnitRulerB a))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U := texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let S := texPreparedChildInnerShortCopyFields ha hA hr hb hs hinner hB hp hbody hret
    let Q := texFixedSecondFirstShortShelf hb hp hB hbody hret
    unaryCountHeader U z.tapeB z.headB s →
    literalShortExtent S z.headB z.tapeB e →
    (∀ i<e,let w:=Q (z.tapeB (unaryCountAddress z.headB i))
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e)) →
    (∀ i<L,let w:=z.tapeA (z.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L)) →
    (∀ i<s,(texChildHeaderPackedWriter hbody).last
      (unitRulerOld hret (z.tapeB (z.headB+Int.ofNat i)))=decide (i+1=s)) →
    (∀ i<2^e,ownsA (unaryCountAddress z.headA i) ∧ scratchA (unaryCountAddress z.headA i)) →
    (∀ i<2^e,ownsB (unaryCountAddress z.headB i) ∧ scratchB (unaryCountAddress z.headB i)) →
    (∀ i<e,countLease (unaryCountAddress z.headB i)) →
    (∀ i≤s,ownsB (z.headB+Int.ofNat i)) →
    (∀ i<s-e,ownsA (unaryCountAddress z.headA i) ∧ stage (unaryCountAddress z.headA i)) →
    (∀ t≤first,ownsA (run base seed t).headA ∧ ownsB (run base seed t).headB) →
    let T := texFixedActualOriginalExpandedWidthTableMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret base k
    let mount := fun c=>texWidthRepeatableOldView (p:=8)
      (texFixedActualOriginalExpandedSeedMaterial k (texFixedActualOriginalRefinedFin146Seed c))
    let R := run T (mount seed)
    let m := 2^e
    let localPaid := (if e=0 then 0 else s+(s-e+s))+
      (1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
    let paid := first+localPaid
    ∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro z raw U S Q header extent shelf long headerChart frameA frameB countGrant headerLease widthGrant baseVisits
    T mount R m localPaid paid
  have earlyPrefix (t : Nat) (ht : t≤first) : R t=mount (run base seed t) :=
    texFixedActualExpandedWidthBeforeCorrectedMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret base k seed first earlier t ht
  let tail := run T (mount z)
  have suffix (t : Nat) : R (first+t)=tail t := by
    have last : R first=mount z := earlyPrefix first (Nat.le_refl _)
    calc
      R (first+t)=run T (R first) t := texActualStartupWidthPrefixRunAdd T (mount seed) first t
      _=tail t := congrArg (fun c=>run T c t) last
  have tailVisits : ∀ t≤localPaid,ownsA (tail t).headA ∧ ownsB (tail t).headB := by
    by_cases zero : e=0
    · have loc : localPaid=4+s := by simp [localPaid,m,zero]
      have atZero : z.state=115 := ready.trans (ite_eq_left zero)
      have fA : ∀ i<1,ownsA (unaryCountAddress z.headA i) ∧ scratchA (unaryCountAddress z.headA i) := by simpa [zero] using frameA
      have fB : ∀ i<1,ownsB (unaryCountAddress z.headB i) ∧ scratchB (unaryCountAddress z.headB i) := by simpa [zero] using frameB
      have oneFit : 1≤L := by simpa [zero] using fit
      intro t ht
      rw [loc] at ht
      exact texFixedActualZeroWidthSkipPrefixVisits ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret
        base z k s L (by omega) oneFit atZero ownsA ownsB scratchA scratchB long headerChart fA fB headerLease t ht
    · have pos : 0<e := Nat.pos_of_ne_zero zero
      have atPos : z.state=114 := ready.trans (ite_eq_right zero)
      have loc : localPaid=(s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s) := by
        unfold localPaid
        rw [ite_eq_right zero]
      intro t ht
      rw [loc] at ht
      exact texFixedActualPositiveWidthPrefixVisits ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret
        base z k s e L pos strict fit atPos ownsA ownsB scratchA scratchB countLease stage
        header extent shelf long headerChart frameA frameB countGrant headerLease widthGrant t ht
  intro t ht
  by_cases early : t≤first
  · rw [earlyPrefix t early]
    exact baseVisits t early
  · have date : first+(t-first)=t := by omega
    have remBound : t-first≤localPaid := by change t≤first+localPaid at ht; omega
    have eq := suffix (t-first)
    rw [date] at eq
    rw [eq]
    exact tailVisits _ remBound

end TwoTapes.Physical.Preparation
