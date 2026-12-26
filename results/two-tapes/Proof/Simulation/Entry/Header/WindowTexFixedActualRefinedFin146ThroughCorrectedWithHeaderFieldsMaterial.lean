module
public import WindowTexFixedActualSelectedSecondCopyGateFromCorrectedMaterial
public import WindowTexFixedActualOriginalCopyThrough145Material
public import WindowTexFixedActualOriginalRefinedFin146Material
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual selected Fin146 body runs from the supplied original
Fin116 seed, through its physically measured first corrected row,
through the actual second copy gate, to first q145. Unlike the
copy-only theorem, the copy gate and its chart are derived here,
including the zero exponent case. No q145 configuration is supplied. -/
theorem texFixedActualRefinedFin146ThroughCorrectedWithHeaderFieldsMaterial {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (base : Table 116 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (seed : Configuration 116 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (first e s L : Nat) (spos : 0<s) (fit : 2^e≤L)
    (earlier : ∀ t<first,(run base seed t).state≠114 ∧ (run base seed t).state≠115)
    (ready : (run base seed first).state=(if e=0 then 115 else 114))
    (ownsA ownsB scratchA scratchB countLease : Int→Prop) :
    let z := run base seed first
    let S := texFixedSecondFirstShortShelf hb hp hB hbody hret
    let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
    (∀ i<e,let w:=S (z.tapeB (unaryCountAddress z.headB i))
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧
      unaryShortShelfLast w=decide (i+1=e)) →
    (∀ i<L,let w:=z.tapeA (z.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L)) →
    (∀ i<s,(texChildHeaderPackedWriter hbody).last (unitRulerOld hret (z.tapeB (z.headB+Int.ofNat i)))=decide (i+1=s)) →
    (∀ i<2^e,ownsA (unaryCountAddress z.headA i) ∧ scratchA (unaryCountAddress z.headA i)) →
    (∀ i<2^e,ownsB (unaryCountAddress z.headB i) ∧ scratchB (unaryCountAddress z.headB i)) →
    (∀ i<e,countLease (unaryCountAddress z.headB i)) →
    (∀ i≤s,ownsB (z.headB+Int.ofNat i)) →
    let D := texFixedActualOriginalSecondDispatcher ha0 hb0 ha hb hA hr hp hB hbody hret base
    let ticks := if e=0 then 0 else unaryCountCompleteAt e
    let cut := first+1+ticks
    let x := run D (literalSecondOldCfg seed) cut
    let m := 2^e
    let paid := cut+m+(m+m)+s
    let T := texFixedActualOriginalRefinedFin146 ha0 hb0 ha hb hA hr hp hB hbody hret base
    let R := run T (texFixedActualOriginalRefinedFin146Seed seed)
    let out := R paid
    (∀ t<paid,(R t).state≠145) ∧ out.state=145 ∧
    out.headA=z.headA ∧ out.headB=z.headB+Int.ofNat s ∧ out.tapeB=x.tapeB ∧
    (∀ i<L,let w:=out.tapeA (out.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L)) ∧
    (∀ i<m,let w:=P.readA (out.tapeA (out.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m)) ∧
    (∀ w,unitRulerOld ha0 (P.readA (out.tapeA w))=unitRulerOld ha0 (P.readA (x.tapeA w))) ∧
    (∀ w,unitRulerBits (texPreparedChildRawA hA hr (out.tapeA w))=
      unitRulerBits (texPreparedChildRawA hA hr (z.tapeA w))) ∧ ticks≤12*m ∧
    (∀ w,texHeaderFlags hbody (unitRulerOld hret (out.tapeB w))=
      texHeaderFlags hbody (unitRulerOld hret (z.tapeB w))) := by
  intro z S P shelf long header frameA frameB countGrant headerLease D ticks cut x m paid T R out
  obtain ⟨before,gate,atA,atB,ruler,longHeld,headerHeld,budget⟩ :=
    texFixedActualSelectedSecondCopyGateFromCorrectedMaterial ha0 hb0 ha hb hA hr hp hB hbody hret
      base seed first e earlier ready ownsA ownsB scratchA scratchB countLease shelf frameA frameB countGrant
  have xA : x.headA=z.headA := atA
  have xB : x.headB=z.headB := atB
  have chart (i : Nat) (hi : i<m) :
      let w:=P.readB (x.tapeB (x.headB+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m) := by
    rw [xB]
    exact ruler i hi
  have longChart (i : Nat) (hi : i<L) :
      let w:=x.tapeA (x.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L) := by
    rw [xA]
    change rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr (x.tapeA (z.headA+Int.ofNat i))))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr (x.tapeA (z.headA+Int.ofNat i))))=decide (i+1=L)
    rw [longHeld]
    exact long i hi
  have headerChart (i : Nat) (hi : i<s) :
      (texChildHeaderPackedWriter hbody).last (unitRulerOld hret (x.tapeB (x.headB+Int.ofNat i)))=decide (i+1=s) := by
    rw [xB]
    change rulerHighBit (texHeaderFlags hbody (unitRulerOld hret
      (x.tapeB (z.headB+Int.ofNat i))))=decide (i+1=s)
    rw [headerHeld]
    exact header i hi
  have ca (i : Nat) (hi : i<m) : ownsA (x.headA+Int.ofNat i) ∧ scratchA (x.headA+Int.ofNat i) := by
    rw [xA]; exact frameA i hi
  have cb (i : Nat) (hi : i<m) : ownsB (x.headB+Int.ofNat i) := by
    rw [xB]; exact (frameB i hi).1
  have hm : 0<m := Nat.pow_pos (by decide)
  have home : ownsA x.headA := by
    have h := (ca 0 hm).1
    simpa using h
  have lease (i : Nat) (hi : i≤s) : ownsB (x.headB+Int.ofNat i) := by
    rw [xB]; exact headerLease i hi
  obtain ⟨pre,mode,homeA,homeB,heldB,lc,sc,width,heldLong⟩ :=
    texFixedActualOriginalCopyThrough145 ha0 hb0 ha hb hA hr hp hB hbody hret
      D (literalSecondOldCfg seed) cut s L m spos hm fit gate before
      ownsA ownsB scratchA scratchB chart longChart headerChart ca cb home lease
  refine ⟨pre,mode,homeA.trans xA,homeB.trans (congrArg (fun q=>q+Int.ofNat s) xB),
    heldB,lc,sc,width,?_,budget,?_⟩
  · intro w
    exact (heldLong w).trans (longHeld w)
  · intro w
    have eq : out.tapeB=x.tapeB := heldB
    rw [eq]
    exact headerHeld w

end TwoTapes.Physical.Preparation
