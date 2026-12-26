module
public import WindowTexActualSelectedFixedR6EnlargedGuidedPositiveStartupProducerFullNavMaterial
public import WindowTexActualR6PreparedEnlargedCleanGuidedFullStartupPaidPrefixMaterial
public import WindowTexActualR6EnlargedSelectedStartupWidthsMaterial
public import WindowTexActualSelectedFullStartupOuterHomeReadyWithVisitsAndNavTiles
public import WindowTexSelectedStartupOuterI1OriginalFields
public import WindowTexActualSelectedFrameI1RawColumnsMaterial
public import WindowTexActualSelectedFixedR6StrictChildCallerMaterial
public import WindowTexRefinedActualPostAllocatorRightCorner
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The exact actual startup producer pose on a previously acquired raw first allocator-stop date. Native first-stop uniqueness on the same fixed raw run identifies the same global producer clock and thus the literal A1+K*L-1 head. No separate selected physical witness or arbitrary new head pose. -/
theorem texActualSelectedFixedR6EnlargedGuidedProducerPoseAtKnownStopMaterial
    {q a b rA p h g k blocks K movingCopy movingFit movingShift movingWrite allLanes ingress opening closing : Nat}
    (hg : 0<h) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hrA : 0<rA)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (mirrorCodec : (Fin (k+1)→Bool)≃Fin h)
    (enc : Fin p≃(Fin k→Fin g×Bool)) (kPos : 0<k) (KPos : 0<K)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row SB : Nat) (positive : 0<s)
    (A1 Bparent : Int) (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB scratchA scratchB countLease stripeLease shelfLease arithB navA : Int→Prop) :
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA rA a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hrA h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hrA hb hp hB hd hr hs hinner) blocks K
    let oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let full:=texActualR6EnlargedCleanGuidedFullStartupMaterial mirrorCodec hg blocks rawFull
      (fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hrA (stationarySlotOld (by decide : 0<2) w))))
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hrA
    let low:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hrA
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let oldA:=texActualParkedASeekMaterial (b:=D) (fun w : Fin A=>home (stationarySlotOld (by decide : 0<2) w)) .reverse
    let gr:=texEpochRecordGuidePos hg
    let highB:=fun w : Fin D=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let H:=texRefinedActualPostAllocatorRightCornerTable (a:=A) highB
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hrA hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr enc
    ∀ (old : Table q A D) (B : Table (2+(4*(W.blocks+2)+16)+3) A D)
      (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
      (direct suffix : Fin (texActualR6CoreExtraMaterial W)→Fin A→Fin D→Instruction (q+texActualR6CoreExtraMaterial W) A D)
      (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
      (T : TexActualEpochGlobalPhaseTablesMaterial A D opening closing)
      (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
      (blank : Fin g) (blankWord : Fin D)
      (c : Configuration Q A D),
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let entry:=lift (texActualR6PreparedModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h)
      (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home low
    let _P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let R:=run S c
    let _wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    let L:=2^s
    let e:=texShortExponent s
    let u:=texShortScale s
    let m:=2^e
    let Bp:=c.headB+Int.ofNat s
    let B0:=Bp+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bp+Int.ofNat (4*L+1+(blocks+2)*m)
    let _q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K SB
      A1 Bparent c logical ordinal cursor ownsA ownsB writesA writesB →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    (∀ i≤4*L+1+((blocks+1)*m-1),ownsB (Bp+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i) ∧ scratchB (B0+Int.ofNat i)) →
    (∀ i<u,arithB (texSelectedArithReverseAddress (Bc-2) i)) →
    (∀ i<K*L,ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i)) →
    ∀ knownTime,
    let oldSeed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)
    (∀ t<knownTime,(run oldFull oldSeed t).state≠allocatorStop) →
    (run oldFull oldSeed knownTime).state=allocatorStop →
    (R (knownTime+1)).headA=A1+Int.ofNat (K*L-1) :=by
  intro W E A D Q rawFull oldFull full allocatorStop home low high oldA gr highB H raw base U V read token first last put
    old B ingressEntry direct suffix repaintStart movingEntry T rootEntry blank blankWord c unit launch core lift zero returned entry
    code prod live done S P R wrap L e u m Bp B0 Bc q50 input frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
    knownTime oldSeed early hit
  have actual:=texActualSelectedFixedR6EnlargedGuidedPositiveStartupProducerFullNavMaterial (blocks:=blocks)
    hg ha0 hN hw ha hA hrA h0 hc hb hp hB hd hh hr hs hinner mirrorCodec enc kPos KPos
    source coins s epochStart row SB positive A1 Bparent logical ordinal coin cursor latch
    ownsA ownsB writesA writesB scratchA scratchB countLease stripeLease shelfLease arithB navA
    old B ingressEntry direct suffix repaintStart movingEntry T rootEntry blank blankWord c
    input frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  obtain ⟨firstPaid,_late,_bound,allocPaid,_allocPos,_allocBound,fields⟩:=actual
  let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
  let cut:=firstPaid+localPaid+(4*(L+L)+1+(blocks+1)*(m+m)+m+m)
  let arithPaid:=if e=0 then 2+s else u+u
  let endTime:=cut+arithPaid+allocPaid
  obtain ⟨_,pose,_,_,_,_,_,_,_,_,_,_,_,_,_,_,nativeEarly,nativeHit,_,_⟩:=fields
  have exactEarly : ∀ t<endTime,(run oldFull oldSeed t).state≠allocatorStop :=nativeEarly
  have exactHit : (run oldFull oldSeed endTime).state=allocatorStop :=nativeHit
  have leFirst : endTime≤knownTime :=by
    by_contra bad
    exact exactEarly knownTime (Nat.lt_of_not_ge bad) hit
  have leSecond : knownTime≤endTime :=by
    by_contra bad
    exact early endTime (Nat.lt_of_not_ge bad) exactHit
  have clock : endTime=knownTime :=Nat.le_antisymm leFirst leSecond
  have atA : (R (endTime+1)).headA=c.headA+Int.ofNat (K*L-1) :=pose
  rw [clock,input.2.1.poseA] at atA
  exact atA

end TwoTapes.Physical.Preparation
