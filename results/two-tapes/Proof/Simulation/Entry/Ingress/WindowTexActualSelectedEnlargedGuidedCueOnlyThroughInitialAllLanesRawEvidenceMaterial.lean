module
public import WindowTexActualSelectedEnlargedGuidedCueOnlyParentPacketRawEvidenceMaterial
public import WindowTexActualSelectedFirstCuePacketMirrorDigitsMaterial
public import WindowTexActualSelectedFirstCuePacketAllLaneMovingMeasuredMaterial
public import WindowTexActualSelectedFirstCuePacketMountedAllLaneMovingReceiptMaterial
public import WindowTexActualR6EpochSentinelCueOnlyAllLaneMeasuredWorkMaterial
public import WindowTexActualSelectedAllLanePhysicalFirstComparatorRowsMaterial
public import WindowTexActualR6CueOnlyAllLaneRetagModeAndPoseMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual exact literal same cue-only fixed P through full native
measured all-lane + final10 raw mount; same one actual acquired
packet additionally carries its genuine observed raw startup
first-stop/reset evidence and true Bp right bit. The native already
verified physical mount body is unchanged, no second chosen child. -/
theorem texActualSelectedEnlargedGuidedCueOnlyThroughInitialAllLanesRawEvidenceMaterial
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
    let oldFull:=texActualSelectedOuterStartupTable hg rawFull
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
    let readyMode:=lift (texActualR6MovingFirstReadyModeMaterial q W)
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
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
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
    ∃ pack : TexActualSelectedFirstCueParentPacketMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg mirrorCodec enc
      (⟨0,kPos⟩:Fin k) blank S P source coins epochStart price row s K blocks A1 Bparent (wrap c) logical ordinal cursor read marked recordLeft
      returned (lift firstOrderEntry) ownsA ownsB writesA writesB,
      (∀ i≤4*L,recordLeft (pack.cue.tapeB (Bparent+Int.ofNat s+Int.ofNat i))=decide (i=0) ∧
        texActualFirstReturnBEndMaterial hd hh hr (texEpochRecordGuidePos hg) (pack.cue.tapeB (Bparent+Int.ofNat s+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0)) ∧
      TexActualSelectedFirstCueLocalBindingMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
        pack.reset pack.cue s blocks Bparent ∧
      TexActualCueRawStopAndResetEvidenceMaterial hN hw ha hA hp oldFull
        (texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)) allocatorStop A1 (K*m)
        pack.reached.tapeA pack.reset.tapeA ∧
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (pack.cue.tapeB (_Bc-1))=1 ∧
      TexActualSelectedFirstCuePacketMountedAllLaneMovingReceiptMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg mirrorCodec enc kPos (⟨0,kPos⟩:Fin k) blank
        S P source coins epochStart price row s K blocks A1 Bparent (wrap c) logical ordinal cursor read marked recordLeft
        returned (lift firstOrderEntry) readyMode ownsA ownsB writesA writesB pack :=by
  intro ingress W E A D Q rawFull oldFull full allocatorStop home low high oldA gr highB H longLo longHi shortLo shortHi B raw base U V read marked token first last put stationaryB recordLeft
    old restLater movingEntry T rootEntry blank blankWord permanentA c hLane hFirstWidth firstOrder allWidth fallback rest local79 firstOrderEntry restDirect next width C ingressEntry suffix unit launch
    resetPut bBits loB hiB aBits lowA highA originA edgeA repaintStart direct core lift readyMode zero returned entry code prod live done S P R wrap L e m SB B0 Bc readEnd
    u Bp rawB0 rawBc q50 smaller input frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant room guideGrant initialEnds initialLeft
  have acquired:=texActualSelectedEnlargedGuidedCueOnlyParentPacketRawEvidenceMaterial (blocks:=blocks)
    hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner mirrorCodec enc kPos Kroom allLanesShape blocksRoom source coins
    s epochStart row price positive A1 Bparent logical ordinal coin cursor latch
    ownsA ownsB writesA writesB scratchA scratchB countLease stripeLease shelfLease arithB navA writeGuide
    old restLater movingEntry T rootEntry blank blankWord permanentA c
    smaller input frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant room guideGrant initialEnds initialLeft
  have acquired' :    ∃ pack : TexActualSelectedFirstCueParentPacketMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg mirrorCodec enc
      (⟨0,kPos⟩:Fin k) blank S P source coins epochStart price row s K blocks A1 Bparent (wrap c) logical ordinal cursor read marked recordLeft
      returned (lift firstOrderEntry) ownsA ownsB writesA writesB,
      (∀ i≤4*L,recordLeft (pack.cue.tapeB (Bparent+Int.ofNat s+Int.ofNat i))=decide (i=0) ∧
        texActualFirstReturnBEndMaterial hd hh hr (texEpochRecordGuidePos hg) (pack.cue.tapeB (Bparent+Int.ofNat s+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0)) ∧
      TexActualSelectedFirstCueLocalBindingMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
        pack.reset pack.cue s blocks Bparent ∧
      TexActualCueRawStopAndResetEvidenceMaterial hN hw ha hA hp oldFull
        (texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)) allocatorStop A1 (K*m)
        pack.reached.tapeA pack.reset.tapeA ∧
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (pack.cue.tapeB (Bc-1))=1 :=acquired
  refine Exists.elim acquired' ?_
  intro pack facts
  obtain ⟨dChart,binding,rawEvidence,rightTag⟩:=facts
  let lane : Fin k:=⟨0,kPos⟩
  have mirrorDigits:=texActualSelectedFirstCuePacketMirrorDigitsMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg mirrorCodec enc kPos lane blank S P
    source coins epochStart price row s K blocks positive Kroom blocksEq A1 Bparent (wrap c) logical ordinal cursor read marked recordLeft returned (lift firstOrderEntry)
    ownsA ownsB writesA writesB pack binding
  have markedFactor (w : Fin D) (l : Fin k) : marked w l=texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg enc l w:=
    (texActualSelectedFullReaderColumnMaterial hA hp hB hp hd hr hg raw enc w l).2.1
  have measured:=texActualSelectedFirstCuePacketAllLaneMovingMeasuredMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg mirrorCodec enc kPos lane blank S P
    source coins epochStart price row s K blocks positive Kroom blocksEq A1 Bparent (wrap c) logical ordinal cursor read marked recordLeft returned (lift firstOrderEntry)
    ownsA ownsB writesA writesB pack markedFactor binding dChart mirrorDigits
  obtain ⟨cost,caps,cut,clock,finalInv,finalMoving,finalRaw,aEcho,bEcho,aPose,bPose⟩:=measured
  let n:=texActualR6OneLaneCountMaterial k*(k-1+1)+10
  let bank:=texActualSelectedAllLanePhysicalTableMaterial kPos ha0 hN hw ha hA hp hb hB hd hh hr mirrorCodec hg enc blank
  let localSeed:=phaseSpliceView (texActualR6LaneEntryMaterial k) pack.cue
  let seed:=phaseSpliceOldCfg 10 (texActualFixedLanePrefixSeedMaterial localSeed (k-1))
  let paid:=texActualLaneClockMaterial cost (k-1+1)+((4*L+1)+(m+m)+(K*m+1))
  let localOut:=run bank seed paid
  let globalR:=run S pack.cue
  let ready:=globalR paid
  have nWidth : n=k*(315+2*k)+10:=texActualSelectedDistinctHighAllLanePrefixWidthMaterial k kPos
  have nRoom : 14≤n:=by
    have h:=Nat.mul_le_mul_right (315+2*k) kPos
    rw [Nat.one_mul] at h
    rw [nWidth]; omega
  have np : 0<n:=by omega
  have room : n≤W.epochAllLaneModes:=by rw [nWidth,allWidth]
  let rRoom : 0+n≤texActualR6CoreRangeWidthMaterial W 8:=by
    change 0+n≤W.epochAllLaneModes
    simpa only [Nat.zero_add] using room
  let stop : Fin n:=⟨n-1,by omega⟩
  let retag:=fun i : Fin n=>lift (texActualR6MovingRangeSubRetagMaterial q W 8 0 rRoom
    (fun l=>if l=stop then some (texActualR6MovingFirstReadyModeMaterial q W) else none) i)
  have seedFacts:=texActualCueOnlyAllLaneLocalSeedFieldsMaterial (texActualR6LaneEntryMaterial k) rfl pack.cue (k-1) 10
  have modeFacts:=texActualR6CueOnlyAllLaneRetagModesMaterial W hFirstWidth rRoom (by omega : 1<n) stop rfl lift seed.state seedFacts.1
  have seedEq : texActualMovingRetagCfgMaterial retag seed=pack.cue:=
    texActualRetagCfgOfFieldsMaterial retag seed pack.cue (modeFacts.1.trans pack.cueState.symm)
      seedFacts.2.1 seedFacts.2.2.1 seedFacts.2.2.2.1 seedFacts.2.2.2.2
  have priorWork : texUnitOriginalRunWork (originalPaperPreDriver P) source coins pack.paid (wrap c)=
    some (texActualNonrootPhysicalWrap (u:=10*D^5+1) (texActualMovingRetagCfgMaterial retag seed) pack.virt pack.ord pack.co pack.cur pack.lat,pack.allReports):=by
    rw [seedEq]; exact pack.work
  have cut' : TexEpochMeasuredBankCut bank seed paid stop ownsA ownsB:=cut
  have early (t : Nat) (ht : t<paid) : (run bank seed t).state.val≠n-1:=by
    intro eq
    exact cut'.first t ht (Fin.ext eq)
  have ordinary (i : Fin 13) (h8 : i≠8) (h10 : i≠10) (h12 : i≠12) (x : Fin A) (y : Fin D) :
      let embed:=fun j : Fin 13=> (⟨j.val,by have h:=j.isLt; omega⟩ : Fin n)
      let row:=firstOrder i x y
      bank (embed i) x y=⟨embed row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ :=
    texActualSelectedAllLanePhysicalFirstComparatorRowsMaterial kPos ha0 hN hw ha hA hp hb hB hd hh hr mirrorCodec hg enc blank i h8 h10 h12 x y
  have actual:=texActualR6EpochSentinelCueOnlyAllLaneMeasuredWorkMaterial W gr hd hr old full allocatorStop oldA H B
    width C hFirstWidth firstOrder np room nRoom bank ordinary direct restLater repaintStart movingEntry token T rootEntry home low
    seed paid early launch high unit pack.virt source coins pack.ord pack.co pack.cur pack.lat ownsA ownsB cut'.visited
    pack.paid (wrap c) pack.allReports priorWork pack.fence
  have replay : ready=texActualMovingRetagCfgMaterial retag localOut :=by
    have h:=actual.1 paid le_rfl
    change run S (texActualMovingRetagCfgMaterial retag seed) paid=texActualMovingRetagCfgMaterial retag localOut at h
    rw [seedEq] at h
    exact h
  have endMode : retag localOut.state=readyMode:=(congrArg retag cut'.hit).trans modeFacts.2
  have readyState : ready.state=readyMode:=(congrArg Configuration.state replay).trans endMode
  have readyTapeA : ready.tapeA=localOut.tapeA:=congrArg Configuration.tapeA replay
  have readyTapeB : ready.tapeB=localOut.tapeB:=congrArg Configuration.tapeB replay
  have readyA : ready.headA=A1+Int.ofNat (K*m):=(congrArg Configuration.headA replay).trans aPose
  have readyB : ready.headB=Bparent+Int.ofNat s+Int.ofNat (4*L+1+m):=(congrArg Configuration.headB replay).trans bPose
  have work : texUnitOriginalRunWork (originalPaperPreDriver P) source coins (pack.paid+paid) (wrap c)=
    some (texActualNonrootPhysicalWrap (u:=10*D^5+1) ready pack.virt pack.ord pack.co pack.cur pack.lat,
      pack.allReports++texTwoTapeOriginalQuietReports globalR pack.cur pack.ord 0 paid) :=by
    have h:=actual.2.1
    change texUnitOriginalRunWork (originalPaperPreDriver P) source coins (pack.paid+paid) (wrap c)=
      some (texActualNonrootPhysicalWrap (u:=10*D^5+1) (run S (texActualMovingRetagCfgMaterial retag seed) paid) pack.virt pack.ord pack.co pack.cur pack.lat,
      pack.allReports++texTwoTapeOriginalQuietReports (run S (texActualMovingRetagCfgMaterial retag seed)) pack.cur pack.ord 0 paid) at h
    rw [seedEq] at h
    exact h
  have mounted : TexActualSelectedFirstCuePacketMountedAllLaneMovingReceiptMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg mirrorCodec enc kPos lane blank
      S P source coins epochStart price row s K blocks A1 Bparent (wrap c) logical ordinal cursor read marked recordLeft returned (lift firstOrderEntry) readyMode
      ownsA ownsB writesA writesB pack :=by
    exact ⟨cost,caps,cut',clock,finalInv,finalMoving,finalRaw,aEcho,bEcho,aPose,bPose,readyState,readyTapeA,readyTapeB,readyA,readyB,work,actual.2.2⟩
  exact ⟨pack,dChart,binding,rawEvidence,rightTag,mounted⟩

end TwoTapes.Physical.Preparation
