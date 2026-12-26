module
public import WindowTexActualSelectedFullStartupStageRawChartsAtKnownStopMaterial
public import WindowTexActualR6EnlargedCleanGuidedFullStartupProjectionMaterial
public import WindowTexActualSelectedBpIngressShortShelfChartMaterial
public import WindowTexActualBpIngressProtectedFieldsMaterial
public import WindowTexActualSelectedFullStartupOuterTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact actual enlarged raw stage charts at the very same
known physical first allocator stop, preserving logical k
for the chosen guide codec and physical blocks for the
raw startup. The actual shortB and arithmetic high and
corrected shelf follow from genuine original raw first-hit
proof, exact new guided raw projection and actual same Bp
protected-field custody. No assumed W chart, stale field,
or equality of old/new outer guide payload. -/
theorem texActualSelectedEnlargedGuidedBpStageRawChartsAtKnownStopMaterial {q a b r p g k : Nat} (hg : 0<g)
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
    (blocks K s : Nat) (positive : 0<s) (kPos : 0<K) (actualTime : Nat)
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
    let B0:=Bp+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bp+Int.ofNat (4*L+1+(blocks+2)*m)
    let _q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    unaryCountHeader U c.tapeB c.headB s →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    (∀ i≤4*L+1+((blocks+1)*m-1),ownsB (Bp+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i) ∧ scratchB (B0+Int.ofNat i)) →
    (∀ i<u,arithB (texSelectedArithReverseAddress (Bc-2) i)) →
    (∀ i<K*L, ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i)) →
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base blocks K
    let oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let seed:=texActualSelectedFullStartupOuterSeed blocks K localSeed
    let R:=run oldFull seed
    let stop:=texActualSelectedFullStartupRawStop blocks K
    let shortLow:=fun w : Fin (2*TexSelectedAllocatorFullA r a)=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hr (stationarySlotOld (by decide : 0<2) w)))
    let stamp:=run (texActualR6EnlargedCleanGuidedFullStartupMaterial mirrorCodec hg blocks rawFull shortLow) seed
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
    rawFull oldFull seed R stop shortLow stamp gr earlier hit beforeEq held
  obtain ⟨oldShort,oldHigh,oldShelf⟩:=
    texActualSelectedFullStartupStageRawChartsAtKnownStopMaterial hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
      entry blocks K s positive kPos actualTime ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
      header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant earlier hit
  have rawBefore (z : Int) : stationarySlotOld gr (before z)=stationarySlotOld gr ((R actualTime).tapeB z) := by
    rw [beforeEq]
    exact (texActualR6EnlargedCleanGuidedFullStartupProjectionMaterial mirrorCodec hg blocks rawFull shortLow seed actualTime).2.2.2.2.2 z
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
  have highBefore : rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hbody hret
      (stationarySlotOld gr (before (Bc-2)))))=true :=by
    rw [rawBefore]
    exact oldHigh
  have bitField:=congrArg (fun v=>v.2.2.2.2.2.1) (held (Bc-2))
  change unitRulerBits (texFixedArithBRead hc hb hp hB hbody hret (stationarySlotOld gr (after (Bc-2))))=
    unitRulerBits (texFixedArithBRead hc hb hp hB hbody hret (stationarySlotOld gr (before (Bc-2)))) at bitField
  have high: rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hbody hret
      (stationarySlotOld gr (after (Bc-2)))))=true :=(congrArg rulerHighBit bitField).trans highBefore
  have shelfBefore : ∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hbody hret (stationarySlotOld gr (before (entry.headB+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e) :=by
    intro i hi
    rw [rawBefore]
    exact oldShelf i hi
  have shelf:=texActualSelectedBpIngressShortShelfChartMaterial hg h0 hc hb hp hB hbody hret before after held entry.headB e shelfBefore
  exact ⟨bShort,high,shelf⟩

end TwoTapes.Physical.Preparation
