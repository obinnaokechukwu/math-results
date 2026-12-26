module
public import WindowTexPreparedNativePhysicalT5LocalCorrectedWithLongChart
public import WindowTexPreparedActualCorrectedHeaderAndShelfObservers
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Concrete 116 original entered child base on the selected once
physical raw A and B carriers. Actual native first-count/paint and
literal original short/scale/trim body. No runtime alphabet wrap. -/
def texFixedActualOriginalPrepared116Material {a b r p : Nat}
    (ha : 0<ConsumedPackedA a)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r)
    (hb : 0<ConsumedPackedB (b))
    (hp : 0<p) (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))) (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (b)))) :
    Table 116 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b) :=
  let Vraw := texConsumedPackedOuterRulerView ha hinner (fun _=>false) (fun _=>false) (fun _=>false)
  let V := texPreparedBankRulerView hA hr hB hp hbody hret Vraw
  let A := texPreparedActualAFramePainter ha hinner hr hp hA hB hbody hret
  let native := texPreparedChildBInnerStripePainter hs hinner hB hp hbody hret A.lowA
  let ab := texPreparedLiftSixBank hA hr hB hp hbody hret
      (rulerDoubleTable (consumedPackedAB (ConsumedPackedA a)
        (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (b)))) ha hinner))
  let ba := texPreparedLiftSixBank hA hr hB hp hbody hret
      (rulerSwapTable (rulerDoubleTable (consumedPackedBA (ConsumedPackedA a)
        (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (b)))) ha hinner)))
  let S := texPreparedChildInnerShortCopyFields ha hA hr hb hs hinner hB hp hbody hret
  let Bank := texOriginalFixedCarrierQ28Bank V A native ab ba
  let suffix := literalShortCopyInstall (literalShortCopyTable S) (literalShortCycleSuffix (literalScaleCycleTable S))
  literalFinalQ100Table (unaryBReturnShortTable Bank suffix) (literalExtraTrimTable S)

/-- The actual currently entered parent gate yields the true
first corrected local physical cut, with native A long and
actual header/short observations. This distinct local theorem
retains the actual Fin116 measured prefix only; later placement
and allocator claims are not part of this result. -/
theorem texFixedActualOriginalPrepared116CorrectedMaterial   {n a b r p : Nat}
    (ha : 0<ConsumedPackedA a)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r)
    (hb : 0<ConsumedPackedB (b))
    (hp : 0<p) (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))) (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (b))))

    (parent : Table n (TexFixedSecondFullA r a) (TexFixedSecondFullB p b)) (gate : Fin n)
    (seed : Configuration (n+116) (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (start s : Nat) (positive : 0<s)
    (ownsA ownsB scratchA scratchB countLease stripeLease shelfLease : Int→Prop) :
    let base := texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let P := phaseSpliceTable parent base gate (0 : Fin 116)
    let c := run P seed start
    let raw := packedUnaryCount (ConsumedPackedA a)
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U := texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let S := texPreparedChildInnerShortCopyFields ha hA hr hb hs hinner hB hp hbody hret
    let Q := texFixedSecondFirstShortShelf hb hp hB hbody hret
    let L := 2^s
    let e := texShortExponent s
    let q50 := unaryCountCompleteAt s+L+L+L+L+1+2*s
    c.state=phaseSpliceOldMode 116 gate →
    unaryCountHeader U c.tapeB c.headB s →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    let localSeed := phaseSpliceView (0 : Fin 116) c
    ∃ first,q50<first ∧ first≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
      extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
      (∀ t<first,(run base localSeed t).state≠114 ∧ (run base localSeed t).state≠115) ∧
      let z := run base localSeed first
      z.state=(if e=0 then 115 else 114) ∧ z.headA=c.headA ∧ z.headB=c.headB ∧
      literalShortExtent S z.headB z.tapeB e ∧ unaryCountHeader U z.tapeB z.headB s ∧
      (∀ i<L,let y:=z.tapeA (z.headA+Int.ofNat i)
        rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr y))=decide (i=0) ∧
        rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr y))=decide (i+1=L)) ∧
      (∀ i<e,let y:=Q (z.tapeB (unaryCountAddress z.headB i))
        unaryShortShelfActive hb y=true ∧ unaryShortShelfFirst y=decide (i=0) ∧
        unaryShortShelfLast y=decide (i+1=e)) ∧
      (∀ i<s,(texChildHeaderPackedWriter hbody).last
        (unitRulerOld hret (z.tapeB (z.headB+Int.ofNat i)))=decide (i+1=s)) := by
  intro base P c raw U S Q L e q50 atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant
    localSeed
  obtain ⟨first,late,bound,earlier,mode,atA,atB,short,kept,_,long⟩ :=
    texPreparedNativePhysicalT5LocalCorrectedWithLongChart ha hA hr hb hs hinner hB hp hbody hret
      parent gate seed start s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant
  let z := run base localSeed first
  refine ⟨first,late,bound,earlier,mode,atA,atB,short,kept,long,?_,?_⟩
  · intro i hi y
    have h := short i hi
    obtain ⟨live,f,l⟩ :=
      texPreparedShortObserversAreActualSecondShelf ha hA hr hb hs hinner hB hp hbody hret
        (z.tapeB (unaryCountAddress z.headB i))
    exact ⟨live.symm.trans h.1,f.symm.trans h.2.1,l.symm.trans h.2.2⟩
  · intro i hi
    have h := (kept i hi).2.2
    exact (texPreparedBankCountLastIsPhysical hA hr hB hp hbody hret raw
      (z.tapeB (unaryCountAddress z.headB i))).symm.trans h

end TwoTapes.Physical.Preparation
