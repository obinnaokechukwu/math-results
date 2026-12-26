module
public import WindowTexActualSelectedFullStartupStageRawChartsAtKnownStopMaterial
public import WindowTexActualSelectedCleanStampedBpArithmeticHighMaterial
public import WindowTexActualSelectedCleanStampedBpShortShelfChartMaterial
public import WindowTexActualR6CleanStampedFullStartupProjectionMaterial
public import WindowTexActualSelectedFullStartupOuterHomeReady
public import WindowTexActualSelectedFullStartupOuterShortShelfMaterial
public import WindowTexActualSelectedFullStartupOuterArithmeticHighMaterial
public import WindowTexActualSelectedStampedStartupArithmeticHighAlignmentMaterial
public import WindowTexActualSelectedFullStartupOuterTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual clean startup and Bp same-witness readback. The raw
short ruler, arithmetic high and positive corrected shelf are derived
at the actual first allocator stop on its literal old table, then
transported by actual clean stamp raw projection and Bp protected
fields. No old/new full tape equality or additional raw chart premise. -/
theorem texActualSelectedCleanBpStageRawChartsAtKnownStopMaterial {q a b r p g k : Nat} (hg : 0<g)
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
    (K s : Nat) (positive : 0<s) (kPos : 0<K) (actualTime : Nat)
    (mirrorCodec : (Fin (k+1)→Bool)≃Fin g)
    (before after : Int→Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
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
    let stamp:=run (texActualR6CleanStampedFullStartupMaterial mirrorCodec hg rawFull) seed
    let gr:=texEpochRecordGuidePos hg
    (∀ t<actualTime,(R t).state≠stop) → (R actualTime).state=stop →
    before=(stamp actualTime).tapeB →
    (∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hbody hret (after z)=
      texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hbody hret (before z)) →
    (∀ i<m,let w:=stationarySlotOld gr (after (B0+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hbody hret w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hbody hret w))=decide (i+1=m)) ∧
    rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hbody hret
      (stationarySlotOld gr (after (Bc-2)))))=true ∧
    ∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hbody hret (stationarySlotOld gr (after (entry.headB+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e) := by
  intro base localSeed c raw U L e u m Bp B0 Bc q50 header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
    rawFull oldFull seed R stop stamp gr earlier hit beforeEq held
  obtain ⟨oldShort,oldHigh,oldShelf⟩:=
    texActualSelectedFullStartupStageRawChartsAtKnownStopMaterial hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
      entry k K s positive kPos actualTime ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
      header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant earlier hit
  have rawBefore (z : Int) : stationarySlotOld gr (before z)=stationarySlotOld gr ((R actualTime).tapeB z) := by
    rw [beforeEq]
    exact (texActualR6CleanStampedFullStartupProjectionMaterial mirrorCodec hg rawFull seed actualTime).2.2.2.2.2 z
  have bShort : ∀ i<m,let w:=stationarySlotOld gr (after (B0+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hbody hret w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hbody hret w))=decide (i+1=m) := by
    intro i hi
    let z:=B0+Int.ofNat i
    have bitPair : unitRulerBits (texFixedSecondBRead hb hp hB hbody hret (stationarySlotOld gr (after z)))=
      unitRulerBits (texFixedSecondBRead hb hp hB hbody hret (stationarySlotOld gr (before z))) :=
      congrArg (fun v=>v.2.2.2.1) (held z)
    have prior : unitRulerBits (texFixedSecondBRead hb hp hB hbody hret (stationarySlotOld gr (before z)))=
      rulerTwoBits (decide (i=0)) (decide (i+1=m)) := by
      rw [rawBefore]
      exact oldShort i hi
    have pair:=bitPair.trans prior
    obtain ⟨lo,hiBit⟩:=rulerTwoBitsRead (decide (i=0)) (decide (i+1=m))
    exact ⟨(congrArg rulerLowBit pair).trans lo,(congrArg rulerHighBit pair).trans hiBit⟩
  have high:=texActualSelectedCleanStampedBpArithmeticHighMaterial mirrorCodec hg h0 hc hb hp hB hbody hret rawFull seed
    stop actualTime actualTime Bc before after earlier hit earlier hit oldHigh beforeEq held
  have shelf:=texActualSelectedCleanStampedBpShortShelfChartMaterial mirrorCodec hg h0 hc hb hp hB hbody hret rawFull seed
    stop actualTime actualTime entry.headB e before after earlier hit earlier hit oldShelf beforeEq held
  exact ⟨bShort,high,shelf⟩

end TwoTapes.Physical.Preparation
