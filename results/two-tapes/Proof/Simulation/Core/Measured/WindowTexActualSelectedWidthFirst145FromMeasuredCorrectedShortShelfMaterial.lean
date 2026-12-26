module
public import WindowTexFixedActualWidthFirst145FromMeasuredCorrectedWithHeaderFieldsMaterial
public import WindowTexActualSelectedPositiveWidthThroughFirst145ShortShelfMaterial
public import WindowTexActualQuietPhysicalWorkConcatMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual same initial Fin116 seed, measured first corrected cut,
then the true positive/zero branch of the fixed expanded width
host. The first 145 and physical charts are obtained on one run.
The corrected measurement is a preceding actual base-run result
and is not an independent manufactured configuration. -/
theorem texActualSelectedWidthFirst145FromMeasuredCorrectedShortShelfMaterial {a b r p : Nat}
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
    (k first s e L : Nat) (positive : 0<e) (strict : e<s) (fit : 2^e≤L)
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
    let T := texFixedActualOriginalExpandedWidthTableMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret base k
    let mount := fun c=>texWidthRepeatableOldView (p:=8)
      (texFixedActualOriginalExpandedSeedMaterial k (texFixedActualOriginalRefinedFin146Seed c))
    let R := run T (mount seed)
    let m := 2^e
    let localPaid := (if e=0 then 0 else s+(s-e+s))+
      (1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
    let paid := first+localPaid
    let out := R paid
    ∀ i<e,let w:=Q (out.tapeB (unaryCountAddress z.headB i))
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧
      unaryShortShelfLast w=decide (i+1=e) := by
  intro z raw U S Q header extent shelf long headerChart frameA frameB countGrant headerLease widthGrant
    T mount R m localPaid paid out
  have earlyPrefix (t : Nat) (ht : t≤first) : R t=mount (run base seed t) :=
    texFixedActualExpandedWidthBeforeCorrectedMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret base k seed first earlier t ht
  let tail := run T (mount z)
  have suffix (t : Nat) : R (first+t)=tail t := by
    have last : R first=mount z := earlyPrefix first (Nat.le_refl _)
    calc
      R (first+t)=run T (R first) t := texActualPhysicalRunAddMaterial T (mount seed) first t
      _=tail t := congrArg (fun c=>run T c t) last
  have finish : out=tail localPaid := suffix localPaid
  have zero : e≠0 := Nat.ne_of_gt positive
  have atPos : z.state=114 := ready.trans (ite_eq_right zero)
  have loc : localPaid=(s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s) := by
    unfold localPaid
    rw [ite_eq_right zero]
  have chart:=texActualSelectedPositiveWidthThroughFirst145ShortShelfMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret
    base z k s e L positive strict fit atPos ownsA ownsB scratchA scratchB countLease stage
    header extent shelf long headerChart frameA frameB countGrant headerLease widthGrant
  have atFinish : out=tail ((s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)) :=
    finish.trans (congrArg tail loc)
  intro i hi
  rw [atFinish]
  exact chart i hi

end TwoTapes.Physical.Preparation
