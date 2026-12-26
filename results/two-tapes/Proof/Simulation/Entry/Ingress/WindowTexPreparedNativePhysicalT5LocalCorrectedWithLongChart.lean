module
public import WindowTexPreparedActualNativeFirstCountLawBundle
public import WindowTexNativeInnerStripeCompleteProofKeeper
public import WindowTexOriginalAbsoluteMountedCorrectedLocalWithLongChart

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Concrete genuine native first count, A long paint, B inner
stripe and original short/scale/trim body on the chosen prepared
raw carrier. The richer stripe keeper is proof-only and the
actual installed paint/return table is proved identical to the
native painter. The measured first corrected local pose follows
from the real parent gate, not an assumed q50 or q114/115. -/
theorem texPreparedNativePhysicalT5LocalCorrectedWithLongChart {n a d r p : Nat}
    (ha : 0<a) (hA : 0<ConsumedPackedA a) (hr : 0<r)
    (hd : 0<d) (hs : 0<UnaryShortShelfB d)
    (hb : 0<UnitRulerB (UnaryShortShelfB d))
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB d))) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB d))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB d)))))))
    (parent : Table n (TexPreparedChildA r a) (TexPreparedChildB p (ConsumedPackedB (UnitRulerB (UnaryShortShelfB d))))) (gate : Fin n)
    (seed : Configuration (n+116) (TexPreparedChildA r a) (TexPreparedChildB p (ConsumedPackedB (UnitRulerB (UnaryShortShelfB d)))))
    (start s : Nat) (positive : 0<s)
    (ownsA ownsB scratchA scratchB countLease stripeLease shelfLease : Int → Prop) :
    let raw := packedUnaryCount a (UnitRulerB (UnaryShortShelfB d)) ha hb
      (fun _=>false) (fun _=>false) (fun _=>false)
    let Vraw := texConsumedPackedOuterRulerView ha hb (fun _=>false) (fun _=>false) (fun _=>false)
    let U := texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let V := texPreparedBankRulerView hA hr hB hp hbody hret Vraw
    let A := texPreparedActualAFramePainter ha hb hr hp hA hB hbody hret
    let native := texPreparedChildBInnerStripePainter hs hb hB hp hbody hret A.lowA
    let ab := texPreparedLiftSixBank hA hr hB hp hbody hret
      (rulerDoubleTable (consumedPackedAB a (UnitRulerB (UnaryShortShelfB d)) ha hb))
    let ba := texPreparedLiftSixBank hA hr hB hp hbody hret
      (rulerSwapTable (rulerDoubleTable (consumedPackedBA a (UnitRulerB (UnaryShortShelfB d)) ha hb)))
    let S := texPreparedChildInnerShortCopyFields ha hA hr hd hs hb hB hp hbody hret
    let Bank := texOriginalFixedCarrierQ28Bank V A native ab ba
    let suffix := literalShortCopyInstall (literalShortCopyTable S) (literalShortCycleSuffix (literalScaleCycleTable S))
    let Child := literalFinalQ100Table (unaryBReturnShortTable Bank suffix) (literalExtraTrimTable S)
    let R := run (phaseSpliceTable parent Child gate (0 : Fin 116)) seed
    let c := R start
    let L := 2^s
    let q50 := unaryCountCompleteAt s+L+L+L+L+1+2*s
    let e := texShortExponent s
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
      (∀ t<first,(run Child localSeed t).state≠114 ∧ (run Child localSeed t).state≠115) ∧
      let z := run Child localSeed first
      z.state=(if e=0 then 115 else 114) ∧ z.headA=localSeed.headA ∧ z.headB=localSeed.headB ∧
      literalShortExtent S z.headB z.tapeB e ∧ unaryCountHeader U z.tapeB z.headB s ∧
      unaryLiveCount (unaryHalfOldLive U z.tapeB z.headB) s=0 ∧
      (∀ i<L,let w:=z.tapeA (z.headA+Int.ofNat i)
        rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
        rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L)) := by
  intro raw Vraw U V A native ab ba S Bank suffix Child R c L q50 e
    atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant localSeed
  obtain ⟨aMatch,banks,lowKeep,highKeep,hold⟩ :=
    texPreparedActualNativeFirstCountLawBundle ha hA hr hd hs hb hB hp hbody hret
  obtain ⟨B,bMatch,_,_,_,countFields,sameRows⟩ :=
    texNativeInnerStripeCompleteProofKeeper ha hs hb hA hr hB hp hbody hret A.lowA
  let proofBank := texOriginalFixedCarrierQ28Bank V A B ab ba
  let proofChild := literalFinalQ100Table (unaryBReturnShortTable proofBank suffix) (literalExtraTrimTable S)
  have bankEq : proofBank=Bank := by
    unfold proofBank Bank texOriginalFixedCarrierQ28Bank
    exact sameRows _
  have childEq : proofChild=Child := by
    unfold proofChild Child
    rw [bankEq]
  let Q := run (phaseSpliceTable parent proofChild gate (0 : Fin 116)) seed
  have runEq : Q=R := by unfold Q R; rw [childEq]
  have actual : (Q start).state=phaseSpliceOldMode 116 gate := by rw [runEq]; exact atGate
  have answer :=
    texOriginalAbsoluteMountedCorrectedLocalWithLongChart V A B S aMatch bMatch countFields hold
      ab ba banks parent gate seed start s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      lowKeep highKeep actual
      (by change unaryCountHeader U (Q start).tapeB (Q start).headB s; rw [runEq]; exact header)
      (by change ∀ i<L,ownsA (unaryCountAddress (Q start).headA i) ∧ scratchA (unaryCountAddress (Q start).headA i); rw [runEq]; exact frameA)
      (by change ∀ i<L,ownsB (unaryCountAddress (Q start).headB i) ∧ scratchB (unaryCountAddress (Q start).headB i); rw [runEq]; exact frameB)
      (by change ∀ i<s,countLease (unaryCountAddress (Q start).headB i); rw [runEq]; exact countGrant)
      (by change ∀ i<L,stripeLease (unaryCountAddress (Q start).headB i); rw [runEq]; exact stripeGrant)
      (by change ∀ i<s,shelfLease (unaryCountAddress (Q start).headB i); rw [runEq]; exact shelfGrant)
      (by change ∀ i<s,scratchB (unaryCountAddress (Q start).headB i); rw [runEq]; exact trimGrant)
  change ∃ first,q50<first ∧ first≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
    extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
    (∀ t<first,(run proofChild (phaseSpliceView (0 : Fin 116) (Q start)) t).state≠114 ∧
      (run proofChild (phaseSpliceView (0 : Fin 116) (Q start)) t).state≠115) ∧
    let z := run proofChild (phaseSpliceView (0 : Fin 116) (Q start)) first
    z.state=(if e=0 then 115 else 114) ∧ z.headA=(Q start).headA ∧ z.headB=(Q start).headB ∧
      literalShortExtent S z.headB z.tapeB e ∧ unaryCountHeader U z.tapeB z.headB s ∧
      unaryLiveCount (unaryHalfOldLive U z.tapeB z.headB) s=0 ∧
      (∀ i<L,let w:=z.tapeA (z.headA+Int.ofNat i)
        rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
        rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L)) at answer
  rw [childEq,runEq] at answer
  exact answer

end TwoTapes.Physical.Preparation
