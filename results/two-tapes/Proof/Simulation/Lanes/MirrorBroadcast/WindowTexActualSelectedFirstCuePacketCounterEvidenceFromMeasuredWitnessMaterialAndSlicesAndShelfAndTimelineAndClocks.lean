module
public import WindowTexActualSelectedFirstCueBoundariesAndSlicesAndShelfAndTimelineAndClocksMaterial
public import WindowTexActualSelectedFirstCueMeasuredDatumOfWitnessMaterialAndSlices
public import WindowTexActualSelectedFirstCuePacketFromMeasuredDatumMaterialAndSlicesAndShelfAndTimelineAndClocks

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Same native measured startup/cue extraction, retaining both
actual A raw evidence and the true complete B arithmetic
stripe through the observed deterministic first allocator stop.
No second child/physical witness and no future execution. -/
theorem texActualSelectedFirstCuePacketCounterEvidenceFromMeasuredWitnessMaterialAndSlicesAndShelfAndTimelineAndClocks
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
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k) (Kroom : 8≤K)
    (allLanesShape : allLanes=k*(315+2*k)+10) (blocksRoom : 10≤blocks)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row price : Nat) (positive : 0<s)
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
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
    let oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let full:=texActualR6EnlargedCleanGuidedFullStartupMaterial mirrorCodec hg blocks rawFull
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
    let _read:=fun w l=>V.symbol (U.keepB w) l
    let _marked:=fun w l=>V.marked (U.keepB w) l
    let _recordLeft : Fin D→Bool:=texEpochRecordLeftRead hg
    ∀ (c : Configuration Q A D) (blank : Fin g)
      (S : Table Q A D)
      (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl Q (10*D^5+1) 1 k g)
        (TexTwoTapeOriginalWord A D) (Fin g)),
    let hFirstWidth : 13≤W.epochAllLaneModes:=by change 13≤allLanes; rw [allLanesShape]; exact texActualFirstOrderAllLaneRoomMaterial k kPos
    let _local79:=texActualFirstReturnSelectedCue79TableMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
    let _firstOrderEntry:=texActualR6FirstOrderEntryMaterial q W hFirstWidth
    let _next:=texActualR6Cue79ReturnEmbedIndexMaterial W kPos 0
    let _C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
    let _lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let _highA:=fun w : Fin A=>rulerHighBit (aBits w)
    let _originA:=fun w : Fin A=>texSelectedAllocatorRawOrigin ha0
      (texActualFirstReturnSelectedANavWordMaterial (r:=p) (a:=a) hN hw ha hA hp w)
    let _edgeA:=fun w : Fin A=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide) w
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let _returned:=lift (texActualR6ReturnedModeMaterial q W)
    let R:=run S c
    let _wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let _B0:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let u:=texShortScale s
    let _q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    c.headA=A1 →
    (∀ (firstPaid allocPaid : Nat),
      let startupLocalPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
      let startupCut:=firstPaid+startupLocalPaid+(4*(L+L)+1+(blocks+1)*(m+m)+m+m)
      let arithPaid:=if e=0 then 2+s else u+u
      let time:=startupCut+arithPaid+allocPaid
      let stampedSeed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)
      (∀ t<time,(run oldFull stampedSeed t).state≠allocatorStop) →
      (run oldFull stampedSeed time).state=allocatorStop →
      (R (time+1)).headA=A1+Int.ofNat (K*L-1)) →
    (∀ (time : Nat) (before after reset cue : Int→Fin D),
      let stampedSeed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)
      (∀ t<time,(run oldFull stampedSeed t).state≠allocatorStop) →
      (run oldFull stampedSeed time).state=allocatorStop →
      before=(run full stampedSeed time).tapeB →
      (∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (after z)=
        texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (before z)) →
      (∀ z,z<Bc-1 → z≠Bc-2 → reset z=after z) →
      (∀ z,z≠Bc-2 → texEpochRecordLeftRead hg (cue z)=texEpochRecordLeftRead hg (reset z)) →
      ∀ i≤4*L,texEpochRecordLeftRead hg (cue (Bparent+Int.ofNat s+Int.ofNat i))=decide (i=0)) →
    TexActualSelectedFirstCueMeasuredWitnessMaterialAndSlices (q:=q) (blocks:=blocks) (K:=K) (movingCopy:=movingCopy) (movingFit:=movingFit) (movingShift:=movingShift) (movingWrite:=movingWrite)
      (allLanes:=allLanes) (opening:=opening) (closing:=closing)
      hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner mirrorCodec enc kPos Kroom allLanesShape blocksRoom
      source coins s epochStart row price positive A1 Bparent logical ordinal coin cursor latch ownsA ownsB writesA writesB permanentA c blank S P →
    TexActualSelectedFirstCueCounterPacketOutputMaterialAndSlicesAndShelfAndTimelineAndClocks (q:=q) (blocks:=blocks) (K:=K) (movingCopy:=movingCopy) (movingFit:=movingFit) (movingShift:=movingShift) (movingWrite:=movingWrite)
      (allLanes:=allLanes) (opening:=opening) (closing:=closing)
      hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner mirrorCodec enc kPos Kroom allLanesShape blocksRoom
      source coins s epochStart row price positive A1 Bparent logical ordinal coin cursor latch ownsA ownsB writesA writesB permanentA c blank S P :=by
  intro ingress W E A D Q rawFull oldFull full allocatorStop home gr raw base U V read marked recordLeft c blank S P
    hFirstWidth local79 firstOrderEntry next C aBits lowA highA originA edgeA lift returned R wrap L e m B0 Bc u q50
    poseA producerFact dLeftFact measured
  obtain ⟨datum,fields⟩:=
    texActualSelectedFirstCueMeasuredDatumOfWitnessMaterialAndSlices (q:=q) (blocks:=blocks) (K:=K) (movingCopy:=movingCopy)
      (movingFit:=movingFit) (movingShift:=movingShift) (movingWrite:=movingWrite)
      (allLanes:=allLanes) (opening:=opening) (closing:=closing)
      hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner mirrorCodec enc kPos Kroom allLanesShape blocksRoom
      source coins s epochStart row price positive A1 Bparent logical ordinal coin cursor latch ownsA ownsB writesA writesB permanentA c blank S P measured
  exact texActualSelectedFirstCuePacketFromMeasuredDatumMaterialAndSlicesAndShelfAndTimelineAndClocks (q:=q) (blocks:=blocks) (K:=K) (movingCopy:=movingCopy)
      (movingFit:=movingFit) (movingShift:=movingShift) (movingWrite:=movingWrite)
      (allLanes:=allLanes) (opening:=opening) (closing:=closing)
      hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner mirrorCodec enc kPos Kroom allLanesShape blocksRoom
      source coins s epochStart row price positive A1 Bparent logical ordinal coin cursor latch ownsA ownsB writesA writesB permanentA c blank S P
      poseA producerFact dLeftFact datum fields

end TwoTapes.Physical.Preparation
