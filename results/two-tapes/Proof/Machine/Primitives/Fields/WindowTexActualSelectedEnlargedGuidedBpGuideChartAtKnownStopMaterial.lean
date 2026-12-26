module
public import WindowTexActualEnlargedFullStartupOuterGuideChartMaterial
public import WindowTexActualEnlargedGuideChartThroughBpMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual selected enlarged allocator guide chronology
supplies the real local W/deposit fields on its attained first
stop. Match its time to the precise already reached selected
old first-stop witness (not an arbitrary elected run), then
transport the full independent outer payload through actual
home/corner B echo and protected Bp writes. No W chart
postulated; distinct enlarged table from outset. -/
theorem texActualSelectedEnlargedGuidedBpGuideChartAtKnownStopMaterial {q a b r p g k : Nat} (hg : 0<g)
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
    (blocks K s : Nat) (positive : 0<s) (kPos : 0<K) (actualTime : Nat) (blocksRoom : 10≤blocks)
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
    let W0:=Bp+Int.ofNat (4*L+1)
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
    (∀ z,W0≤z → z<Bc-2 →
      texEpochRecordLeftRead hg (after z)=decide (z=W0) ∧
      (∀ l,texEpochLaneGuideRead mirrorCodec hg (after z) l=decide (l=Fin.last k ∧ z=W0+Int.ofNat (6*m))) ∧
      texEpochMirrorHighMarker mirrorCodec hg (after z)=false) ∧
    (texEpochRecordLeftRead hg (after (Bc-2))=true ∧
      (∀ l,texEpochLaneGuideRead mirrorCodec hg (after (Bc-2)) l=decide (l=Fin.last k)) ∧
      texEpochMirrorHighMarker mirrorCodec hg (after (Bc-2))=true) :=by
  intro base localSeed c raw U L e u m Bp B0 Bc W0 _q50 header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
    rawFull oldFull seed R stop shortLow stamp earlier hit beforeEq held
  obtain ⟨total,oldEarly,oldHit,_newEarly,_newHit,_indexed,_mirror,localW,depositChart⟩:=
    texActualEnlargedFullStartupOuterGuideChartMaterial hg mirrorCodec ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
      entry blocks K s positive kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
      header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  have actualEarly : ∀ t<total,(R t).state≠stop :=oldEarly
  have actualHit : (R total).state=stop :=oldHit
  have totalEq : total=actualTime :=by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun later=>actualEarly actualTime later hit)
    · exact Nat.le_of_not_gt (fun later=>earlier total later actualHit)
  rw [totalEq] at localW depositChart
  have B0Eq : B0=W0+Int.ofNat ((blocks+1)*m-1) :=by
    unfold B0 W0
    have sumCast : Int.ofNat (4*L+1+((blocks+1)*m-1))=
        Int.ofNat (4*L+1)+Int.ofNat ((blocks+1)*m-1) :=(Int.ofNat_add_ofNat _ _).symm
    rw [sumCast,←Int.add_assoc]
  have BcEq : Bc=W0+Int.ofNat ((blocks+2)*m) :=by
    unfold Bc W0
    have sumCast : Int.ofNat (4*L+1+(blocks+2)*m)=
        Int.ofNat (4*L+1)+Int.ofNat ((blocks+2)*m) :=(Int.ofNat_add_ofNat _ _).symm
    rw [sumCast,←Int.add_assoc]
  have localInterval : ∀ z,W0≤z → z<W0+Int.ofNat ((blocks+1)*m-1) →
      texEpochRecordLeftRead hg ((stamp actualTime).tapeB z)=decide (z=W0) ∧
      (∀ l,texEpochLaneGuideRead mirrorCodec hg ((stamp actualTime).tapeB z) l=decide (l=Fin.last k ∧ z=W0+Int.ofNat (6*m))) ∧
      texEpochMirrorHighMarker mirrorCodec hg ((stamp actualTime).tapeB z)=false :=by
    rw [←B0Eq]
    exact localW
  have physicalDeposit : ∀ i<m,let z:=W0+Int.ofNat ((blocks+1)*m-1)+Int.ofNat i
      texEpochRecordLeftRead hg ((stamp actualTime).tapeB z)=decide (i+1=m) ∧
      (∀ l,texEpochLaneGuideRead mirrorCodec hg ((stamp actualTime).tapeB z) l=(decide (l=Fin.last k)&&decide (i+1=m))) ∧
      texEpochMirrorHighMarker mirrorCodec hg ((stamp actualTime).tapeB z)=decide (i+1=m) :=by
    rw [←B0Eq]
    exact depositChart
  have mp : 0<m :=Nat.two_pow_pos e
  have actual:=texActualEnlargedGuideChartThroughBpMaterial mirrorCodec hg h0 hc hb hp hB hbody hret
    (stamp actualTime).tapeB before after W0 blocks m mp blocksRoom beforeEq held localInterval physicalDeposit
  rw [BcEq]
  exact actual

end TwoTapes.Physical.Preparation
