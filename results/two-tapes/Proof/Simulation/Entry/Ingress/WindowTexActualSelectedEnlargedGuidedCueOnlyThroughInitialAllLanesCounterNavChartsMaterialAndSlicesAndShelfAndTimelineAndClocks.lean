module
public import WindowTexActualSelectedFirstCueBoundariesAndSlicesAndShelfAndTimelineAndClocksMaterial
public import WindowTexActualSelectedFirstCueCounterMountedBoundaryMaterial
public import WindowTexActualSelectedEnlargedGuidedCueOnlyThroughInitialAllLanesCounterEvidenceMaterialAndSlicesAndShelfAndTimelineAndClocks
public import WindowTexActualCueNavLowEdgeOfRawStopEvidenceMaterial
public import WindowTexActualSelectedFullStartupCounterAtKnownStopMaterial
public import WindowTexLiteralAllocatorScaleCost
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Same literal measured startup/cue/all-lane mounted witness.
The actual old allocator first-stop Nav and counter charts now
instantiate both compact observed evidence packets on the same
physical cue. No new child, future trace or whole old table
identity. -/
theorem texActualSelectedEnlargedGuidedCueOnlyThroughInitialAllLanesCounterNavChartsMaterialAndSlicesAndShelfAndTimelineAndClocks
    {q a b p h g k blocks K movingCopy movingFit movingShift movingWrite allLanes opening closing : Nat}{OA : Type}
    (hg : 0<h) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (mirrorCodec : (Fin (k+1) → Bool)≃Fin h)
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k) (Kroom : 8≤K)
    (allLanesShape : allLanes=k*(315+2*k)+10) (blocksRoom : 10≤blocks) (blocksEq : blocks=k+10)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row price : Nat) (positive : 0<s)
    (A1 Bparent : Int) (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB scratchA scratchB countLease stripeLease shelfLease arithB navA writeGuide : Int → Prop) :
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
    let _oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let full:=texActualR6EnlargedCleanGuidedFullStartupMaterial mirrorCodec hg blocks rawFull
      (fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w))))
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let low:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hp
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let oldA:=texActualParkedASeekMaterial (b:=D) (fun w : Fin A=>home (stationarySlotOld (by decide : 0<2) w)) .reverse
    let gr:=texEpochRecordGuidePos hg
    let highB:=fun w : Fin D=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let H:=texRefinedActualPostAllocatorRightCornerTable (a:=A) highB
    let longLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) w)))
    let longHi:=fun w : Fin A=>rulerHighBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) w)))
    let shortLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let shortHi:=high
    let B:=texRefinedActualReverseTwoSidedBpBank hg h0 hc hb hp hB hd hr blocks longLo longHi shortLo shortHi
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr enc
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp h0 hc hb hB hd hh hr hg
    let recordLeft:=texEpochRecordLeftRead hg
    ∀ (old : Table q A D)
      (restLater : Fin (texActualR6CoreExtraMaterial W) → Fin A → Fin D → Instruction (q+texActualR6CoreExtraMaterial W) A D)
      (movingEntry : Fin W.movingCopy)
      (T : TexActualEpochGlobalPhaseTablesMaterial A D opening closing)
      (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
      (blank : Fin g) (blankWord : Fin D)
      (permanentA : Option (TexTwoTapeOriginalWord A D)→OA)
      (c : Configuration Q A D),
    let hLane : 0<W.lanes:=kPos
    let hFirstWidth : 13≤W.epochAllLaneModes:=by change 13≤allLanes; rw [allLanesShape]; exact texActualFirstOrderAllLaneRoomMaterial k kPos
    let firstOrder:=texActualSelectedFirstOrderTableMaterial kPos mirrorCodec hg hp ha hA hd hh hr enc
    let allWidth : W.epochAllLaneModes=k*(315+2*k)+10:=allLanesShape
    let fallback:=texActualR6SelectedAllLanePhysicalRestMaterial W kPos allWidth ha0 hN hw ha hA hp hb hB hd hh hr mirrorCodec hg enc blank restLater
    let rest:=texActualR6FirstOrderPrefixSuffixMaterial W hFirstWidth firstOrder fallback
    let local79:=texActualFirstReturnSelectedCue79TableMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
    let firstOrderEntry:=texActualR6FirstOrderEntryMaterial q W hFirstWidth
    let restDirect:=texActualR6Cue79ReturnDirectMaterial W hLane local79 (44:Fin 79) (78:Fin 79) firstOrderEntry rest
    let next:=texActualR6Cue79ReturnEmbedIndexMaterial W hLane 0
    let width : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k :=rfl
    let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let ingressEntry:=texActualR6FirstIngressEntryMaterial W width
    let suffix:=texActualR6FirstIngressSuffixMaterial W width C rest
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let resetPut:=texActualFirstReturnRepaintPutMaterial (r:=p) (a:=a) ha0 hN hw ha hA hp
    let bBits:=texActualFirstReturnSelectedBShortBitsMaterial (p:=p) (b:=b) (g:=h) hb hp hB hd hr hg
    let loB:=fun w : Fin D=>rulerLowBit (bBits w)
    let hiB:=fun w : Fin D=>rulerHighBit (bBits w)
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
    let lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let _highA:=fun w : Fin A=>rulerHighBit (aBits w)
    let _originA:=fun w : Fin A=>texSelectedAllocatorRawOrigin ha0
      (texActualFirstReturnSelectedANavWordMaterial (r:=p) (a:=a) hN hw ha hA hp w)
    let _edgeA:=fun w : Fin A=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide) w
    let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
    let direct:=texActualR6FirstResetDirectMaterial W resetPut loB hiB lowA next restDirect
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let _readyMode:=lift (texActualR6MovingFirstReadyModeMaterial q W)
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
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let _R:=run S c
    let _wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let SB:=blocks+15
    let _B0:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let _Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let readEnd:=fun w : Fin D=>stationaryTaggedSlotLast
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr w))))
    let u:=texShortScale s
    let Bp:=c.headB+Int.ofNat s
    let rawB0:=Bp+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let rawBc:=Bp+Int.ofNat (4*L+1+(blocks+2)*m)
    let _q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    (∀ sz ix,sz<s→∀ (aHome bHome:Int)(x:Configuration Q A D)(data:TexActualVirtualRecordMaterial k g)
      (ctrl:Fin 1)(ord co cur:Nat)(lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))),
      TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart ix sz K SB
        aHome bHome x data ord cur ownsA ownsB writesA writesB→
      (∀ i≤4*2^sz,readEnd (x.tapeB (bHome+Int.ofNat sz+Int.ofNat i))=(if i=4*2^sz then (1:Fin 2) else 0)) →
      (∀ i≤4*2^sz,recordLeft (x.tapeB (bHome+Int.ofNat sz+Int.ofNat i))=decide (i=0)) →
      TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
        epochStart price ix sz K SB aHome bHome x data ctrl ord co cur lat ownsA ownsB) →
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K SB
      A1 Bparent c logical ordinal cursor ownsA ownsB writesA writesB →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    (∀ i≤4*L+1+((blocks+1)*m-1),ownsB (Bp+Int.ofNat i)) →
    (∀ i<m,ownsB (rawB0+Int.ofNat i) ∧ scratchB (rawB0+Int.ofNat i)) →
    (∀ i<u,arithB (texSelectedArithReverseAddress (rawBc-2) i)) →
    (∀ i<K*L,ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i)) →
    (s+4*L+1+(blocks+2)*m≤SB*L) →
    (∀ z,Bparent≤z → z≤rawBc-1 → writeGuide z) →
    (∀ i≤4*L,readEnd (c.tapeB (Bparent+Int.ofNat s+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0)) →
    (∀ i≤4*L,recordLeft (c.tapeB (Bparent+Int.ofNat s+Int.ofNat i))=decide (i=0)) →
    TexActualSelectedFirstCueCounterNavMountedOutputMaterialAndSlicesAndShelfAndTimelineAndClocks (q:=q) (blocks:=blocks) (K:=K) (movingCopy:=movingCopy) (movingFit:=movingFit) (movingShift:=movingShift) (movingWrite:=movingWrite)
      (allLanes:=allLanes) (opening:=opening) (closing:=closing)
      hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner mirrorCodec enc kPos Kroom allLanesShape blocksRoom
      source coins s epochStart row price positive A1 Bparent logical ordinal coin cursor latch ownsA ownsB writesA writesB permanentA c blank S P :=by
  intro ingress W E A D Q rawFull oldFull full allocatorStop home low high oldA gr highB H longLo longHi shortLo shortHi B raw base U V read marked token first last put stationaryB recordLeft
    old restLater movingEntry T rootEntry blank blankWord permanentA c hLane hFirstWidth firstOrder allWidth fallback rest local79 firstOrderEntry restDirect next width C ingressEntry suffix unit launch
    resetPut bBits loB hiB aBits lowA highA originA edgeA repaintStart direct core lift readyMode zero returned entry code prod live done S P R wrap L e m SB B0 Bc readEnd
    u Bp rawB0 rawBc q50 smaller input frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant room guideGrant initialEnds initialLeft
  have acquired:=texActualSelectedEnlargedGuidedCueOnlyThroughInitialAllLanesCounterEvidenceMaterialAndSlicesAndShelfAndTimelineAndClocks (blocks:=blocks)
    hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner mirrorCodec enc kPos Kroom allLanesShape blocksRoom blocksEq source coins
    s epochStart row price positive A1 Bparent logical ordinal coin cursor latch
    ownsA ownsB writesA writesB scratchA scratchB countLease stripeLease shelfLease arithB navA writeGuide
    old restLater movingEntry T rootEntry blank blankWord permanentA c
    smaller input frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant room guideGrant initialEnds initialLeft
  have acquired' : TexActualSelectedFirstCueCounterMountedOutputMaterialAndSlicesAndShelfAndTimelineAndClocks (q:=q) (blocks:=blocks) (K:=K) (movingCopy:=movingCopy) (movingFit:=movingFit) (movingShift:=movingShift) (movingWrite:=movingWrite)
      (allLanes:=allLanes) (opening:=opening) (closing:=closing)
      hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner mirrorCodec enc kPos Kroom allLanesShape blocksRoom
      source coins s epochStart row price positive A1 Bparent logical ordinal coin cursor latch ownsA ownsB writesA writesB permanentA c blank S P :=acquired
  unfold TexActualSelectedFirstCueCounterMountedOutputMaterialAndSlicesAndShelfAndTimelineAndClocks at acquired'
  obtain ⟨pack,dChart,binding,rawEvidence,rightTag,counterEvidence,mounted,acquiredSlices,shelfEvidence⟩:=acquired'
  unfold TexActualSelectedFirstCueCounterNavMountedOutputMaterialAndSlicesAndShelfAndTimelineAndClocks
  let seed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)
  let rawSeed:=texActualSelectedOuterStartupProject hg (phaseSpliceView (0:Fin 116) c)
  have hdr : unaryCountHeader base rawSeed.tapeB rawSeed.headB s:=by
    intro i hi
    have h:=input.2.1.header i hi
    rw [←input.2.1.poseB] at h
    exact h
  have KPos:0<K:=(by decide : 0<8).trans_le Kroom
  have wp:0<K*m:=Nat.mul_pos KPos (Nat.two_pow_pos e)
  have size : 2^u*(K*m)=K*L:=by
    calc
      2^u*(K*m)=K*(2^u*m):=by ac_rfl
      _=K*L:=congrArg (fun t:Nat=>K*t) (texLiteralAllocatorWidthTimesSlots s).1
  have pose : pack.producer.headA=A1+Int.ofNat (2^u*(K*m)-1):=by
    rw [size]
    exact pack.producerPose
  have flag : ∀ i<2^u*(K*m),stationarySlotPayload (by decide : 0<2) (pack.reached.tapeA (pack.producer.headA-Int.ofNat i))=
      if i=K*m-1 then (1:Fin 2) else 0:=by
    rw [size]
    exact pack.startupFlag
  have navFact : TexActualFullStartupNavLowAtObservedStopMaterial hN hw ha hA hp oldFull seed allocatorStop c.headA (2^u) (K*m):=by
    intro time earlier hit j hj t ht
    exact texActualSelectedFullStartupNavLowAtKnownStopMaterial hg ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      c blocks K s positive KPos time ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
      hdr frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant earlier hit j hj t ht
  have cueNav:=texActualCueNavLowEdgeOfRawStopEvidenceMaterial hN hw ha hA hp oldFull seed allocatorStop
    A1 c.headA pack.producer.headA (K*m) (2^u) wp pack.reached.tapeA pack.reset.tapeA pack.cue.tapeA
    input.2.1.poseA pose flag rawEvidence navFact (fun z hz=>pack.resetExteriorA z (.inr hz)) pack.cueFlag pack.cueNav
  let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
  let ALo:=Bc-2-Int.ofNat (u-1)
  have bPose : c.headB=Bparent:=input.2.1.poseB
  have counterObserved : ∀ time : Nat,(∀ t<time,(run oldFull seed t).state≠allocatorStop) →
      (run oldFull seed time).state=allocatorStop →
      (∀ i<u,let w:=(run oldFull seed time).tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) ∧
      texSlotCounterValue u (fun i=>F.digit ((run oldFull seed time).tapeB (ALo+Int.ofNat i)))=0:=by
    intro time earlier hit
    have actual:=texActualSelectedFullStartupCounterAtKnownStopMaterial hg ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      c blocks K s positive KPos time ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
      hdr frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant earlier hit
    let addr (i:Nat):Int:=c.headB+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)-2-Int.ofNat (u-1)+Int.ofNat i
    have wanted : (∀ i<u,F.lo ((run oldFull seed time).tapeB (addr i))=decide (i=0)∧
      F.hi ((run oldFull seed time).tapeB (addr i))=decide (i+1=u)) ∧
      texSlotCounterValue u (fun i=>F.digit ((run oldFull seed time).tapeB (addr i)))=0:=actual
    have addrEq (i:Nat):addr i=ALo+Int.ofNat i:=by
      dsimp only [addr,ALo,Bc]
      rw [bPose]
    simpa only [addrEq] using wanted
  have cueCounter:=texActualCueCounterChartOfRawStopEvidenceMaterial F oldFull seed allocatorStop ALo u pack.cue.tapeB
    counterObserved counterEvidence
  exact ⟨pack,dChart,binding,rawEvidence,rightTag,counterEvidence,mounted,cueNav,cueCounter,acquiredSlices,shelfEvidence⟩

end TwoTapes.Physical.Preparation
