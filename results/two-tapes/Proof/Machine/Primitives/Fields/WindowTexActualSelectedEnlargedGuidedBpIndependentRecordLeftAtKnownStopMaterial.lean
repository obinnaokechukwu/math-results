module
public import WindowTexActualEnlargedFullStartupRecordLeftAtKnownStopMaterial
public import WindowTexActualEnlargedGuideChartThroughBpMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected enlarged first allocator-stop D independent RecordLeft transported through the true acquired same-P home/corner B echo and measured Bp protected outer payload. This is the genuine original parent D left chart, not inferred from its end marker or logical columns. -/
theorem texActualSelectedEnlargedGuidedBpIndependentRecordLeftAtKnownStopMaterial {q a b r p g k : Nat} (hg : 0<g)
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
    (blocks K s : Nat) (positive : 0<s) (kPos : 0<K) (actualTime : Nat) (_blocksRoom : 10≤blocks)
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
    let _W0:=Bp+Int.ofNat (4*L+1)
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
    (∀ t<actualTime,(R t).state≠stop) → (R actualTime).state=stop →
    before=(stamp actualTime).tapeB →
    (∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hbody hret (after z)=
      texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hbody hret (before z)) →
    ∀ i≤4*L,texEpochRecordLeftRead hg (after (Bp+Int.ofNat i))=texEpochRecordLeftRead hg (entry.tapeB (Bp+Int.ofNat i)) :=by
  intro base localSeed c raw U L e u m Bp B0 Bc W0 _q50 header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
    rawFull oldFull seed R stop shortLow stamp earlier hit beforeEq held i hi
  have left:=texActualEnlargedFullStartupRecordLeftAtKnownStopMaterial hg mirrorCodec ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
    entry blocks K s positive kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
    header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant actualTime earlier hit actualTime le_rfl i hi
  let gr:=texEpochRecordGuidePos hg
  let z:=Bp+Int.ofNat i
  have payload : stationarySlotPayload gr (after z)=stationarySlotPayload gr ((stamp actualTime).tapeB z) :=by
    have eq:=congrArg Prod.fst (held z)
    change stationarySlotPayload gr (after z)=stationarySlotPayload gr (before z) at eq
    rw [beforeEq] at eq
    exact eq
  have actual : texEpochRecordLeftRead hg (after z)=texEpochRecordLeftRead hg ((stamp actualTime).tapeB z) :=by
    unfold texEpochRecordLeftRead
    exact congrArg (fun w=>decide (stationarySlotPayload (by decide : 0<2) w=(1:Fin 2))) payload
  exact actual.trans left

end TwoTapes.Physical.Preparation
