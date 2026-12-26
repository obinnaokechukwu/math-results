module
public import WindowTexActualSelectedFullStartupOuterHomeReady
public import WindowTexActualSelectedFullStartupOuterShortShelfMaterial
public import WindowTexActualSelectedFullStartupOuterArithmeticHighMaterial
public import WindowTexActualSelectedStampedStartupArithmeticHighAlignmentMaterial
public import WindowTexActualSelectedFullStartupOuterTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Recover actual short ruler, arithmetic high and corrected shelf at
one specified genuine first allocator stop of the literal old startup.
Each independently measured witness is identified with this exact
state-clock on the same table/seed by native first-stop uniqueness;
there is no independently chosen tape or added raw chart premise. -/
theorem texActualSelectedFullStartupStageRawChartsAtKnownStopMaterial {q a b r p g : Nat} (hg : 0<g)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (entry : Configuration q (2*TexSelectedAllocatorFullA r a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (k K s : Nat) (positive : 0<s) (kPos : 0<K) (actualTime : Nat)
    (ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA : Int→Prop) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let localSeed:=phaseSpliceView (0:Fin 116) entry
    let c:=texActualSelectedOuterStartupProject hg localSeed
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let L:=2^s
    let e:=texShortExponent s
    let u:=texShortScale s
    let m:=2^e
    let Bp:=c.headB+Int.ofNat s
    let B0:=Bp+Int.ofNat (4*L+1+((k+1)*m-1))
    let Bc:=Bp+Int.ofNat (4*L+1+(k+2)*m)
    let _q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    unaryCountHeader U c.tapeB c.headB s →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    (∀ i≤4*L+1+((k+1)*m-1),ownsB (Bp+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i) ∧ scratchB (B0+Int.ofNat i)) →
    (∀ i<u,arithB (texSelectedArithReverseAddress (Bc-2) i)) →
    (∀ i<K*L, ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i)) →
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K
    let oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let seed:=texActualSelectedFullStartupOuterSeed k K localSeed
    let R:=run oldFull seed
    let stop:=texActualSelectedFullStartupRawStop k K
    (∀ t<actualTime,(R t).state≠stop) → (R actualTime).state=stop →
    (∀ i<m,unitRulerBits (texFixedSecondBRead hb hp hB hbody hret
      (stationarySlotOld (texEpochRecordGuidePos hg) ((R actualTime).tapeB (B0+Int.ofNat i))))=
      rulerTwoBits (decide (i=0)) (decide (i+1=m))) ∧
    rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hbody hret
      (stationarySlotOld (texEpochRecordGuidePos hg) ((R actualTime).tapeB (Bc-2)))))=true ∧
    ∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hbody hret (stationarySlotOld (texEpochRecordGuidePos hg) ((R actualTime).tapeB (entry.headB+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e) := by
  intro base localSeed c raw U L e u m Bp B0 Bc q50 header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
    rawFull oldFull seed R stop earlier hit
  let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
  let paid:=if e=0 then 2+s else u+u
  let endClock:=fun (first alloc : Nat)=>first+localPaid+(4*(L+L)+1+(k+1)*(m+m)+m+m)+paid+alloc
  obtain ⟨firstH,_,_,restH⟩:=texActualSelectedFullStartupOuterHomeReady hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
    entry k K s positive kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
    header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  obtain ⟨allocH,_,_,fieldsH⟩:=restH
  obtain ⟨firstH0,hitH0,_,_,_,_,_,_,shortH0,_,_⟩:=fieldsH
  have firstH1 : ∀ t<endClock firstH allocH,(R t).state≠stop := firstH0
  have hitH1 : (R (endClock firstH allocH)).state=stop := hitH0
  have timeH:=texActualSelectedSameFirstStopClockMaterial (fun t=>(R t).state) stop
    (endClock firstH allocH) actualTime firstH1 hitH1 earlier hit
  have shortH : ∀ i<m,unitRulerBits (texFixedSecondBRead hb hp hB hbody hret
      (stationarySlotOld (texEpochRecordGuidePos hg) ((R (endClock firstH allocH)).tapeB (B0+Int.ofNat i))))=
      rulerTwoBits (decide (i=0)) (decide (i+1=m)) := shortH0
  rw [timeH] at shortH
  obtain ⟨firstA,_,_,restA⟩:=texActualSelectedFullStartupOuterArithmeticHighMaterial hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
    entry k K s positive kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
    header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  obtain ⟨allocA,_,_,fieldsA⟩:=restA
  obtain ⟨firstA0,hitA0,highA0⟩:=fieldsA
  have firstA1 : ∀ t<endClock firstA allocA,(R t).state≠stop := firstA0
  have hitA1 : (R (endClock firstA allocA)).state=stop := hitA0
  have timeA:=texActualSelectedSameFirstStopClockMaterial (fun t=>(R t).state) stop
    (endClock firstA allocA) actualTime firstA1 hitA1 earlier hit
  have highA : rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hbody hret
      (stationarySlotOld (texEpochRecordGuidePos hg) ((R (endClock firstA allocA)).tapeB (Bc-2)))))=true := highA0
  rw [timeA] at highA
  refine ⟨shortH,highA,?_⟩
  by_cases zero : e=0
  · intro i hi
    omega
  · have posE : 0<texShortExponent s := Nat.pos_of_ne_zero zero
    obtain ⟨firstS,_,_,restS⟩:=texActualSelectedFullStartupOuterShortShelfMaterial hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
      entry k K s positive posE kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
      header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
    obtain ⟨allocS,_,_,fieldsS⟩:=restS
    obtain ⟨firstS0,hitS0,shelfS0⟩:=fieldsS
    have firstS1 : ∀ t<endClock firstS allocS,(R t).state≠stop := firstS0
    have hitS1 : (R (endClock firstS allocS)).state=stop := hitS0
    have timeS:=texActualSelectedSameFirstStopClockMaterial (fun t=>(R t).state) stop
      (endClock firstS allocS) actualTime firstS1 hitS1 earlier hit
    have shelfS : ∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hbody hret (stationarySlotOld (texEpochRecordGuidePos hg) ((R (endClock firstS allocS)).tapeB (entry.headB+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e) := shelfS0
    rw [timeS] at shelfS
    exact shelfS

end TwoTapes.Physical.Preparation
