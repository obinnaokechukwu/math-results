module
public import WindowTexActualEnlargedStartupRecordLeftFromMeasuredModesMaterial
public import WindowTexActualEnlargedFullStartupOuterPlacementAndDepositModesMaterial
public import WindowTexActualR6EnlargedCleanGuidedStartupChartFromModesMaterial
public import WindowTexActualR6EnlargedCleanGuidedMirrorCorridorMaterial
public import WindowTexActualSelectedArithmeticBLeaseFromPlacementMaterial
public import WindowTexActualEnlargedPlacementGuideIntervalChartMaterial
public import WindowTexActualR6EnlargedCleanGuidedDepositChartFromModesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The complete actual selected enlarged startup on the already acquired raw allocator-stop date preserves independent physical RecordLeft throughout the original D interval, by the genuine exhaustive produced author chronology. The first-stop uniqueness aligns the same raw and new chosen table; no separately chosen supplied clock. -/
theorem texActualEnlargedFullStartupRecordLeftAtKnownStopMaterial {q a b r p g logical : Nat} (hg : 0<g)
    (D : (Fin (logical+1)→Bool)≃Fin g)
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
    (k K s : Nat) (positive : 0<s) (kPos : 0<K)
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
    let outerSeed:=texActualSelectedFullStartupOuterSeed k K localSeed
    let old:=run (texActualSelectedOuterStartupTable hg rawFull) outerSeed
    let _W:=Bp+Int.ofNat (4*L+1)
    let shortLow:=fun (w : Fin (2*TexSelectedAllocatorFullA r a))=>
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hr (stationarySlotOld (by decide : 0<2) w)))
    let T:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg k rawFull shortLow
    let R:=run T outerSeed
    ∀ knownTime,
    (∀ t<knownTime,(old t).state≠texActualSelectedFullStartupRawStop k K) →
    (old knownTime).state=texActualSelectedFullStartupRawStop k K →
    ∀ t≤knownTime,∀ i≤4*L,
      texEpochRecordLeftRead hg ((R t).tapeB (Bp+Int.ofNat i))=
      texEpochRecordLeftRead hg (outerSeed.tapeB (Bp+Int.ofNat i)) :=by
  intro base localSeed c raw U L e u m Bp B0 Bc _q50 header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant rawFull outerSeed old W shortLow T R
    knownTime first earlierHit
  obtain ⟨total,beginShort,timeFit,earlier,hit,beforeShort,forwardShort,reverseShort,_startB,_atCut,pre,dep,post⟩:=
    texActualEnlargedFullStartupOuterPlacementAndDepositModesMaterial hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
      entry k K s positive kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
      header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  have before : ∀ t<total,(old t).state≠texActualSelectedFullStartupRawStop k K :=earlier
  have stop : (old total).state=texActualSelectedFullStartupRawStop k K :=hit
  have firstLe : total≤knownTime :=by
    by_contra bad
    exact before knownTime (Nat.lt_of_not_ge bad) earlierHit
  have secondLe : knownTime≤total :=by
    by_contra bad
    exact first total (Nat.lt_of_not_ge bad) stop
  have sameClock : total=knownTime :=Nat.le_antisymm firstLe secondLe
  have B0Eq : B0=W+Int.ofNat ((k+1)*m-1) :=by
    unfold B0 W
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
  have mp : 0<m :=Nat.two_pow_pos e
  have upper : Bp+Int.ofNat (4*L)<W :=by
    change Bp+Int.ofNat (4*L)<Bp+Int.ofNat (4*L+1)
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr (Nat.lt_succ_self _)) _
  have held:=texActualEnlargedStartupRecordLeftFromMeasuredModesMaterial D hg k rawFull shortLow outerSeed W m beginShort total mp
    timeFit Bp (Bp+Int.ofNat (4*L)) upper beforeShort forwardShort reverseShort pre
    (by intro i hi; rw [←B0Eq]; exact dep i hi) post
  intro t ht i hi
  have ht' : t≤total :=by rw [sameClock]; exact ht
  exact held t ht' (Bp+Int.ofNat i)
    (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)))
    (Int.add_le_add_left (Int.ofNat_le.mpr hi) Bp)

end TwoTapes.Physical.Preparation
