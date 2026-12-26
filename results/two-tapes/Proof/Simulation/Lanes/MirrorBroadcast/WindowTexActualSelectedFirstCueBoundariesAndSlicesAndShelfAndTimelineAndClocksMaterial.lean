module
public import WindowTexActualSelectedFirstCueBoundariesAndSlicesMaterial
public import WindowTexActualCueShelfRawStopEvidenceMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The same acquired physical packet, original slices, and its single
observed old-startup corrected shelf raw evidence. No new child execution. -/
def TexActualSelectedFirstCueCounterPacketOutputMaterialAndSlicesAndShelfAndTimelineAndClocks
    {q a b p h g k blocks K movingCopy movingFit movingShift movingWrite allLanes opening closing : Nat}{OA:Type}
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
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k) (_Kroom : 8≤K)
    (allLanesShape : allLanes=k*(315+2*k)+10) (_blocksRoom : 10≤blocks)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row price : Nat) (_positive : 0<s)
    (A1 Bparent : Int) (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB : Int → Prop)
    (permanentA:Option (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))→OA) :
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    ∀ (_c : Configuration Q A D) (_blank : Fin g)
      (_S : Table Q A D)
      (_P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl Q (10*D^5+1) 1 k g)
        (TexTwoTapeOriginalWord A D) (Fin g)),
    Prop :=
  fun c blank S P =>
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
    let oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let _full:=texActualR6EnlargedCleanGuidedFullStartupMaterial mirrorCodec hg blocks rawFull
      (fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w))))
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let _home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let _gr:=texEpochRecordGuidePos hg
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let recordLeft:=texEpochRecordLeftRead hg
    let hFirstWidth : 13≤W.epochAllLaneModes:=by change 13≤allLanes; rw [allLanesShape]; exact texActualFirstOrderAllLaneRoomMaterial k kPos
    let _local79:=texActualFirstReturnSelectedCue79TableMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
    let firstOrderEntry:=texActualR6FirstOrderEntryMaterial q W hFirstWidth
    let _next:=texActualR6Cue79ReturnEmbedIndexMaterial W kPos 0
    let _C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
    let _lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let _highA:=fun w : Fin A=>rulerHighBit (aBits w)
    let _originA:=fun w : Fin A=>texSelectedAllocatorRawOrigin ha0
      (texActualFirstReturnSelectedANavWordMaterial (r:=p) (a:=a) hN hw ha hA hp w)
    let _edgeA:=fun w : Fin A=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide) w
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let _R:=run S c
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let _B0:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let u:=texShortScale s
    let _q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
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
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (pack.cue.tapeB (Bc-1))=1 ∧
      TexActualCueCounterRawStopEvidenceMaterial
        (texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr))
        oldFull (texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)) allocatorStop
        (Bc-2-Int.ofNat (u-1)) u pack.cue.tapeB ∧
      TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA A1 Bc e K (blocks+15)
        (pack.startupPaid+pack.ingressPaid) pack.childPaid pack.resetPaid c pack.child pack.finish
        (0:Fin 1) pack.virt ordinal coin cursor pack.ord pack.co pack.cur latch pack.lat logical pack.logicalOut pack.childRows ownsA ownsB ∧
      (TexActualCueShelfRawStopEvidenceMaterial
        (fun w=>texRefinedActualShortShelfObservation hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) w))
        oldFull (texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)) allocatorStop
        Bparent e pack.cue.tapeB ∧
      pack.reset.state=lift (texActualR6CoreModeMaterial q W 6 (texActualR6Cue79ReturnEmbedIndexMaterial W kPos 0)) ∧
      (let cueN:=2*(2*m)+1
       let cueHigh:=Bparent+Int.ofNat s+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat (2*(2*m))
       let capPaid:=2+m+(m+m+2)
       let cueStage:=(if e=0 then 1 else e)+cueN+cueN
       let destPaid:=((2+((Bc-2-Bparent).toNat+1)+s)+((4*L+1)+(4*L+1-2*L)))+(cueN+cueN)
       let cueHome:=cueN+((cueHigh-Bparent).toNat+1)+s
       pack.cuePaid=capPaid+(1+(cueStage+(if e=0 then 0 else 1+e)+(destPaid+cueN+cueHome)))) ∧
      pack.reset=run S (run S pack.finish 2) pack.resetPaid ∧
      pack.cue=run S pack.reset pack.cuePaid ∧
      (∀ z,z<Bc-1→stationarySlotOld (texEpochRecordGuidePos hg) (pack.reset.tapeB z)=
        stationarySlotOld (texEpochRecordGuidePos hg) (pack.reached.tapeB z)) ∧
      (∃ time:Nat,
        let seed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)
        let cornerAt:=time+1+(K*L+((if K%2=0 then 1 else m)+1))
        let beforeBp:=run S c cornerAt
        let bpPaid:=1+((blocks+2)*(m+m)+4*(L+L))+(s+1)
        (∀ t<time,(run oldFull seed t).state≠allocatorStop) ∧ (run oldFull seed time).state=allocatorStop ∧
        pack.startupPaid=cornerAt+(bpPaid+1) ∧ pack.reached=run S c pack.startupPaid ∧
        beforeBp.tapeB=(run _full seed time).tapeB ∧
        (∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (pack.reached.tapeB z)=
          texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (beforeBp.tapeB z))) ∧
      (let center:=fun _ : Fin k=>2*L
       let stageLen:=((Bc-2)-Bparent).toNat+1
       let stageCut:=(1+(4*m+2))+((4*m+1)+((Bc-2-Bparent).toNat+1+s))
       let n:=4*m+1
       let bill:=fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
       let stagePaid:=stageLen+(stageCut+(List.ofFn bill).sum)
       let aTime:=((Bc-1)-(Bparent+Int.ofNat s)).toNat+1+1
       let pTime:=(s+1)+(e+(e+e))+s
       let localPaid:=if e=0 then aTime+11+2 else pTime+aTime+(e+(e+e)+2+e)+(n+(n+n+(e+e)))
       pack.ingressPaid=stagePaid+1+localPaid) ∧
      pack.resetPaid=2+K*m+(K*m+(m-(if K%2=0 then m-1 else 0))+2) ∧
      (∀ z,z<Bc-1→z≠Bc-2→pack.reset.tapeB z=pack.reached.tapeB z))

def TexActualSelectedFirstCueCounterMountedOutputMaterialAndSlicesAndShelfAndTimelineAndClocks
    {q a b p h g k blocks K movingCopy movingFit movingShift movingWrite allLanes opening closing : Nat}{OA:Type}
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
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k) (_Kroom : 8≤K)
    (allLanesShape : allLanes=k*(315+2*k)+10) (_blocksRoom : 10≤blocks)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row price : Nat) (_positive : 0<s)
    (A1 Bparent : Int) (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB : Int → Prop)
    (permanentA:Option (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))→OA) :
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    ∀ (_c : Configuration Q A D) (_blank : Fin g)
      (_S : Table Q A D)
      (_P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl Q (10*D^5+1) 1 k g)
        (TexTwoTapeOriginalWord A D) (Fin g)),
    Prop :=
  fun c blank S P =>
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
    let oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let _full:=texActualR6EnlargedCleanGuidedFullStartupMaterial mirrorCodec hg blocks rawFull
      (fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w))))
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let _home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let _gr:=texEpochRecordGuidePos hg
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let recordLeft:=texEpochRecordLeftRead hg
    let hFirstWidth : 13≤W.epochAllLaneModes:=by change 13≤allLanes; rw [allLanesShape]; exact texActualFirstOrderAllLaneRoomMaterial k kPos
    let _local79:=texActualFirstReturnSelectedCue79TableMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
    let firstOrderEntry:=texActualR6FirstOrderEntryMaterial q W hFirstWidth
    let _next:=texActualR6Cue79ReturnEmbedIndexMaterial W kPos 0
    let _C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
    let _lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let _highA:=fun w : Fin A=>rulerHighBit (aBits w)
    let _originA:=fun w : Fin A=>texSelectedAllocatorRawOrigin ha0
      (texActualFirstReturnSelectedANavWordMaterial (r:=p) (a:=a) hN hw ha hA hp w)
    let _edgeA:=fun w : Fin A=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide) w
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let readyMode:=lift (texActualR6MovingFirstReadyModeMaterial q W)
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let _R:=run S c
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let _B0:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let u:=texShortScale s
    let _q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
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
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (pack.cue.tapeB (Bc-1))=1 ∧
      TexActualCueCounterRawStopEvidenceMaterial
        (texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr))
        oldFull (texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)) allocatorStop
        (Bc-2-Int.ofNat (u-1)) u pack.cue.tapeB ∧
      TexActualSelectedFirstCuePacketMountedAllLaneMovingReceiptMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg mirrorCodec enc kPos (⟨0,kPos⟩:Fin k) blank
        S P source coins epochStart price row s K blocks A1 Bparent (wrap c) logical ordinal cursor read marked recordLeft
        returned (lift firstOrderEntry) readyMode ownsA ownsB writesA writesB pack ∧
      TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA A1 Bc e K (blocks+15)
        (pack.startupPaid+pack.ingressPaid) pack.childPaid pack.resetPaid c pack.child pack.finish
        (0:Fin 1) pack.virt ordinal coin cursor pack.ord pack.co pack.cur latch pack.lat logical pack.logicalOut pack.childRows ownsA ownsB ∧
      (TexActualCueShelfRawStopEvidenceMaterial
        (fun w=>texRefinedActualShortShelfObservation hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) w))
        oldFull (texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)) allocatorStop
        Bparent e pack.cue.tapeB ∧
      pack.reset.state=lift (texActualR6CoreModeMaterial q W 6 (texActualR6Cue79ReturnEmbedIndexMaterial W kPos 0)) ∧
      (let cueN:=2*(2*m)+1
       let cueHigh:=Bparent+Int.ofNat s+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat (2*(2*m))
       let capPaid:=2+m+(m+m+2)
       let cueStage:=(if e=0 then 1 else e)+cueN+cueN
       let destPaid:=((2+((Bc-2-Bparent).toNat+1)+s)+((4*L+1)+(4*L+1-2*L)))+(cueN+cueN)
       let cueHome:=cueN+((cueHigh-Bparent).toNat+1)+s
       pack.cuePaid=capPaid+(1+(cueStage+(if e=0 then 0 else 1+e)+(destPaid+cueN+cueHome)))) ∧
      pack.reset=run S (run S pack.finish 2) pack.resetPaid ∧
      pack.cue=run S pack.reset pack.cuePaid ∧
      (∀ z,z<Bc-1→stationarySlotOld (texEpochRecordGuidePos hg) (pack.reset.tapeB z)=
        stationarySlotOld (texEpochRecordGuidePos hg) (pack.reached.tapeB z)) ∧
      (∃ time:Nat,
        let seed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)
        let cornerAt:=time+1+(K*L+((if K%2=0 then 1 else m)+1))
        let beforeBp:=run S c cornerAt
        let bpPaid:=1+((blocks+2)*(m+m)+4*(L+L))+(s+1)
        (∀ t<time,(run oldFull seed t).state≠allocatorStop) ∧ (run oldFull seed time).state=allocatorStop ∧
        pack.startupPaid=cornerAt+(bpPaid+1) ∧ pack.reached=run S c pack.startupPaid ∧
        beforeBp.tapeB=(run _full seed time).tapeB ∧
        (∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (pack.reached.tapeB z)=
          texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (beforeBp.tapeB z))) ∧
      (let center:=fun _ : Fin k=>2*L
       let stageLen:=((Bc-2)-Bparent).toNat+1
       let stageCut:=(1+(4*m+2))+((4*m+1)+((Bc-2-Bparent).toNat+1+s))
       let n:=4*m+1
       let bill:=fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
       let stagePaid:=stageLen+(stageCut+(List.ofFn bill).sum)
       let aTime:=((Bc-1)-(Bparent+Int.ofNat s)).toNat+1+1
       let pTime:=(s+1)+(e+(e+e))+s
       let localPaid:=if e=0 then aTime+11+2 else pTime+aTime+(e+(e+e)+2+e)+(n+(n+n+(e+e)))
       pack.ingressPaid=stagePaid+1+localPaid) ∧
      pack.resetPaid=2+K*m+(K*m+(m-(if K%2=0 then m-1 else 0))+2) ∧
      (∀ z,z<Bc-1→z≠Bc-2→pack.reset.tapeB z=pack.reached.tapeB z))

def TexActualSelectedFirstCueCounterNavMountedOutputMaterialAndSlicesAndShelfAndTimelineAndClocks
    {q a b p h g k blocks K movingCopy movingFit movingShift movingWrite allLanes opening closing : Nat}{OA:Type}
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
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k) (_Kroom : 8≤K)
    (allLanesShape : allLanes=k*(315+2*k)+10) (_blocksRoom : 10≤blocks)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row price : Nat) (_positive : 0<s)
    (A1 Bparent : Int) (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB : Int → Prop)
    (permanentA:Option (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))→OA) :
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    ∀ (_c : Configuration Q A D) (_blank : Fin g)
      (_S : Table Q A D)
      (_P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl Q (10*D^5+1) 1 k g)
        (TexTwoTapeOriginalWord A D) (Fin g)),
    Prop :=
  fun c blank S P =>
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
    let oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let _full:=texActualR6EnlargedCleanGuidedFullStartupMaterial mirrorCodec hg blocks rawFull
      (fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w))))
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let _home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let _gr:=texEpochRecordGuidePos hg
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let recordLeft:=texEpochRecordLeftRead hg
    let hFirstWidth : 13≤W.epochAllLaneModes:=by change 13≤allLanes; rw [allLanesShape]; exact texActualFirstOrderAllLaneRoomMaterial k kPos
    let _local79:=texActualFirstReturnSelectedCue79TableMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
    let firstOrderEntry:=texActualR6FirstOrderEntryMaterial q W hFirstWidth
    let _next:=texActualR6Cue79ReturnEmbedIndexMaterial W kPos 0
    let _C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
    let _lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let _highA:=fun w : Fin A=>rulerHighBit (aBits w)
    let _originA:=fun w : Fin A=>texSelectedAllocatorRawOrigin ha0
      (texActualFirstReturnSelectedANavWordMaterial (r:=p) (a:=a) hN hw ha hA hp w)
    let _edgeA:=fun w : Fin A=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide) w
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let readyMode:=lift (texActualR6MovingFirstReadyModeMaterial q W)
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let _R:=run S c
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let _B0:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let u:=texShortScale s
    let _q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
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
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (pack.cue.tapeB (Bc-1))=1 ∧
      TexActualCueCounterRawStopEvidenceMaterial
        (texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr))
        oldFull (texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)) allocatorStop
        (Bc-2-Int.ofNat (u-1)) u pack.cue.tapeB ∧
      TexActualSelectedFirstCuePacketMountedAllLaneMovingReceiptMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg mirrorCodec enc kPos (⟨0,kPos⟩:Fin k) blank
        S P source coins epochStart price row s K blocks A1 Bparent (wrap c) logical ordinal cursor read marked recordLeft
        returned (lift firstOrderEntry) readyMode ownsA ownsB writesA writesB pack ∧
      (∀ j<2^u,∀ t<K*m,let z:=A1+Int.ofNat (j*(K*m)+t)
        rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (pack.cue.tapeA z)))=decide (t=0) ∧
        stationarySlotPayload (by decide : 0<2) (pack.cue.tapeA z)=
          (if j=0 then if t+1=K*m then (1:Fin 2) else 0 else if j+1=2^u ∧ t=0 then 1 else 0)) ∧
      (let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
        let ALo:=Bc-2-Int.ofNat (u-1)
        (∀ i<u,let w:=pack.cue.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) ∧
        texSlotCounterValue u (fun i=>F.digit (pack.cue.tapeB (ALo+Int.ofNat i)))=0) ∧
      TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA A1 Bc e K (blocks+15)
        (pack.startupPaid+pack.ingressPaid) pack.childPaid pack.resetPaid c pack.child pack.finish
        (0:Fin 1) pack.virt ordinal coin cursor pack.ord pack.co pack.cur latch pack.lat logical pack.logicalOut pack.childRows ownsA ownsB ∧
      (TexActualCueShelfRawStopEvidenceMaterial
        (fun w=>texRefinedActualShortShelfObservation hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) w))
        oldFull (texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)) allocatorStop
        Bparent e pack.cue.tapeB ∧
      pack.reset.state=lift (texActualR6CoreModeMaterial q W 6 (texActualR6Cue79ReturnEmbedIndexMaterial W kPos 0)) ∧
      (let cueN:=2*(2*m)+1
       let cueHigh:=Bparent+Int.ofNat s+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat (2*(2*m))
       let capPaid:=2+m+(m+m+2)
       let cueStage:=(if e=0 then 1 else e)+cueN+cueN
       let destPaid:=((2+((Bc-2-Bparent).toNat+1)+s)+((4*L+1)+(4*L+1-2*L)))+(cueN+cueN)
       let cueHome:=cueN+((cueHigh-Bparent).toNat+1)+s
       pack.cuePaid=capPaid+(1+(cueStage+(if e=0 then 0 else 1+e)+(destPaid+cueN+cueHome)))) ∧
      pack.reset=run S (run S pack.finish 2) pack.resetPaid ∧
      pack.cue=run S pack.reset pack.cuePaid ∧
      (∀ z,z<Bc-1→stationarySlotOld (texEpochRecordGuidePos hg) (pack.reset.tapeB z)=
        stationarySlotOld (texEpochRecordGuidePos hg) (pack.reached.tapeB z)) ∧
      (∃ time:Nat,
        let seed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)
        let cornerAt:=time+1+(K*L+((if K%2=0 then 1 else m)+1))
        let beforeBp:=run S c cornerAt
        let bpPaid:=1+((blocks+2)*(m+m)+4*(L+L))+(s+1)
        (∀ t<time,(run oldFull seed t).state≠allocatorStop) ∧ (run oldFull seed time).state=allocatorStop ∧
        pack.startupPaid=cornerAt+(bpPaid+1) ∧ pack.reached=run S c pack.startupPaid ∧
        beforeBp.tapeB=(run _full seed time).tapeB ∧
        (∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (pack.reached.tapeB z)=
          texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (beforeBp.tapeB z))) ∧
      (let center:=fun _ : Fin k=>2*L
       let stageLen:=((Bc-2)-Bparent).toNat+1
       let stageCut:=(1+(4*m+2))+((4*m+1)+((Bc-2-Bparent).toNat+1+s))
       let n:=4*m+1
       let bill:=fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
       let stagePaid:=stageLen+(stageCut+(List.ofFn bill).sum)
       let aTime:=((Bc-1)-(Bparent+Int.ofNat s)).toNat+1+1
       let pTime:=(s+1)+(e+(e+e))+s
       let localPaid:=if e=0 then aTime+11+2 else pTime+aTime+(e+(e+e)+2+e)+(n+(n+n+(e+e)))
       pack.ingressPaid=stagePaid+1+localPaid) ∧
      pack.resetPaid=2+K*m+(K*m+(m-(if K%2=0 then m-1 else 0))+2) ∧
      (∀ z,z<Bc-1→z≠Bc-2→pack.reset.tapeB z=pack.reached.tapeB z))

end TwoTapes.Physical.Preparation
