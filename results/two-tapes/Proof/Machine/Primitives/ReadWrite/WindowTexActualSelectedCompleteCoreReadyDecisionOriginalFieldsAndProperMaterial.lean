module
public import WindowTexActualSelectedFirstReadyDecisionOriginalFieldsRunMaterial
public import WindowTexActualSelectedFirstPostOutputNonreturnMaterial
public import WindowTexActualMeasuredMountedOriginalFieldsAndProperMaterial
public import WindowTexActualSelectedEnlargedCompleteCueCoreMaterial
public import WindowTexActualR6EpochSentinelCueOnlyReadyDecisionMeasuredWorkMaterialAndReplay
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual adjacent ready28 and decision20 mounts, specialized
to the single literal complete corrected enlarged core. These
measured local inputs are on the exact same attained configuration;
the chosen global S and P are definitionally that core and its
ordinary selected epoch sentinel, not an older physical program. -/
theorem texActualSelectedCompleteCoreReadyDecisionOriginalFieldsAndProperMaterial {q a b p h g k K opening closing:Nat}
    (hg:0<h) (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner:0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (D:(Fin (k+1)→Bool)≃Fin h) (enc:Fin p≃(Fin k→Fin g×Bool)) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB:Int→Prop) :
    let blocks:=k+10
    let allLanes:=k*(315+2*k)+10
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let A:=2*TexSelectedAllocatorFullA p a
    let BSize:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1
    ∀ (old:Table q A BSize)
      (baseRest:Fin (texActualR6CoreExtraMaterial W)→Fin A→Fin BSize→Instruction (q+texActualR6CoreExtraMaterial W) A BSize)
      (T:TexActualEpochGlobalPhaseTablesMaterial A BSize opening closing)
      (rootEntry:Fin (q+texActualR6CoreExtraMaterial W)) (blank:Fin g) (blankWord:Fin BSize)
      (x:Configuration Q A BSize) (readyPaid decisionPaid:Nat) (last:Bool),
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
    let _full:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks rawFull
      (fun w:Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) w))))
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k (texOriginalActualMovingFullReturnCount K k+20)
      (texActualDetectorAllFitCount k) (texOriginalActualAllSuccessfulShiftCount k) (112+(k+116)*(k-1+1)) allLanes ingress
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let rootLow:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hp
    let workHigh:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) w)))
    let _oldA:=texActualParkedASeekMaterial (b:=BSize) (fun w:Fin A=>home (stationarySlotOld (by decide:0<2) w)) .reverse
    let gr:=texEpochRecordGuidePos hg
    let hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let _loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let _H:=texRefinedActualPostAllocatorRightCornerTable (a:=A) hiB
    let longLo:=fun w:Fin A=>rulerLowBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide:0<2) w)))
    let longHi:=fun w:Fin A=>rulerHighBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide:0<2) w)))
    let shortLo:=fun w:Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) w)))
    let _B:=texRefinedActualReverseTwoSidedBpBank hg h0 hc hb hp hB hd hr blocks longLo longHi shortLo workHigh
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr enc
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let core:=texActualSelectedEnlargedCompleteCueCoreMaterial (K:=K) hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner D enc hk blank old baseRest
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h) (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home rootLow
    let _P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let _wrap (z:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) z (0:Fin 1) ordinal coin cursor latch
    let _Work:=texUnitOriginalRunWork (originalPaperPreDriver _P) source coins
    let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc blank
    let y:=run prep.ready (phaseSpliceView (0:Fin 28) x) readyPaid
    let z:=run prep.decision (phaseSpliceView (0:Fin 20) y) decisionPaid
    let paid:=readyPaid+decisionPaid
    x.state=lift (texActualR6MovingFirstReadyModeMaterial q W) →
    TexOriginalMeasuredWriteBank prep.ready (phaseSpliceView (0:Fin 28) x) readyPaid y ownsA ownsB →
    y.state=27 →
    (∀ t<decisionPaid,(run prep.decision (phaseSpliceView (0:Fin 20) y) t).state≠(15:Fin 20) ∧
      (run prep.decision (phaseSpliceView (0:Fin 20) y) t).state≠(19:Fin 20)) →
    z.state=(if last then (19:Fin 20) else 15) →
    (∀ t≤decisionPaid,ownsA (run prep.decision (phaseSpliceView (0:Fin 20) y) t).headA ∧
      ownsB (run prep.decision (phaseSpliceView (0:Fin 20) y) t).headB) →
    let Aobs:=fun w:Fin A=>consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    let Bobs:=texActualHeaderDigitObserveMaterial hd hr gr
    ∀t≤paid,(∀z,Aobs ((run S x t).tapeA z)=Aobs (x.tapeA z)) ∧
      (∀z,Bobs ((run S x t).tapeB z)=Bobs (x.tapeB z)) ∧ (run S x t).state≠returned :=by
  intro blocks allLanes ingress W A BSize Q old baseRest T rootEntry blank blankWord x readyPaid decisionPaid last
    rawFull full allocatorStop home rootLow workHigh oldA gr hiB loB H longLo longHi shortLo B raw base U V read token put unit launch
    core lift zero returned code prod live done S _P _wrap _Work prep y z paid mode measured stop early decisionStop visits Aobs Bobs
  let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
  let parentRight:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
  let low:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let high:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let incoming:=texActualAllMovingIncomingTableMaterial hk hp hd hh hr hg D enc low high slotLow
  let post:=texActualR6ConcreteMovingPostBanksMaterial hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc
  let late:=texActualSelectedEnlargedCompleteLateDirectMaterial W hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg enc blank baseRest
  let movingTable:=texActualR6ConcreteMovingEntryTableMaterial hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc
  let body:=texOriginalActualMovingFullReturnTable (K:=K) hk ha0 hN hw ha hA hp hd hh hr hg D enc loB hiB
  let decision:=texOriginalActualMovingLastDecisionTable (a:=A) F D hg ⟨0,hk⟩ parentRight
  let returnRest:=texActualR6MovingReturnSuffixMaterial (K:=K) (k:=k) W rfl rfl rfl body decision late
  let entryRest:=texActualR6MovingEntrySuffixMaterial W movingTable returnRest
  let preRest:=texActualR6MovingPrefixSuffixMaterial W prep incoming entryRest
  let postRest:=texActualR6MovingPostSuffixMaterial W rfl post preRest
  let fitShift:=texActualR6MovingFitShiftSuffixMaterial W rfl rfl rfl hk hp hd hh hr hg D enc low high slotLow parentRight hiB loB postRest
  let n8:=texActualR6OneLaneCountMaterial k*(k-1+1)+10
  have exactWidth:n8=allLanes:=texActualSelectedDistinctHighAllLanePrefixWidthMaterial k hk
  have np8:0<n8:=by rw [exactWidth]; dsimp [allLanes]; omega
  have room8:n8≤W.epochAllLaneModes:=by rw [exactWidth]; rfl
  let bank8:=texActualSelectedAllLanePhysicalTableMaterial hk ha0 hN hw ha hA hp hb hB hd hh hr D hg enc blank
  let hOrder:13≤W.epochAllLaneModes:=texActualFirstOrderAllLaneRoomMaterial k hk
  let order:=texActualSelectedFirstOrderTableMaterial hk D hg hp ha hA hd hh hr enc
  let fallback:=texActualR6AllLanePhysicalRestMaterial W np8 room8 bank8 fitShift
  let rest:=texActualR6FirstOrderPrefixSuffixMaterial W hOrder order fallback
  let local79:=texActualFirstReturnSelectedCue79TableMaterial hk D hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
  let firstOrderEntry:=texActualR6FirstOrderEntryMaterial q W hOrder
  let restDirect:=texActualR6Cue79ReturnDirectMaterial W hk local79 (44:Fin 79) (78:Fin 79) firstOrderEntry rest
  let next:=texActualR6Cue79ReturnEmbedIndexMaterial W hk 0
  let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg hk D enc
  let resetPut:=texActualFirstReturnRepaintPutMaterial (r:=p) (a:=a) ha0 hN hw ha hA hp
  let bBits:=texActualFirstReturnSelectedBShortBitsMaterial (p:=p) (b:=b) (g:=h) hb hp hB hd hr hg
  let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
  let resetLoB:=fun w:Fin BSize=>rulerLowBit (bBits w)
  let resetHiB:=fun w:Fin BSize=>rulerHighBit (bBits w)
  let resetLowA:=fun w:Fin A=>rulerLowBit (aBits w)
  let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
  let direct:=texActualR6FirstResetDirectMaterial W resetPut resetLoB resetHiB resetLowA next restDirect
  let movingEntry:Fin W.movingCopy:=⟨0,by change 0<texOriginalActualMovingFullReturnCount K k+20; omega⟩
  have mounted:=texActualR6EpochSentinelCueOnlyReadyDecisionMeasuredWorkMaterialAndReplay W rfl rfl rfl rfl hk hp hd hh hr hg D enc
    low high slotLow parentRight hiB loB old full allocatorStop oldA H B C post prep incoming direct entryRest np8 room8 bank8 hOrder order
    repaintStart movingEntry token T rootEntry home rootLow x readyPaid decisionPaid ownsA ownsB last measured stop early decisionStop visits
    launch workHigh unit (0:Fin 1) source coins ordinal coin cursor latch mode
  obtain ⟨_actualZ,_endEq,_endMode,_work,_actualVisits,readyReplay,decisionReplay⟩:=mounted
  let readyBank:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W prep incoming (0:Fin 4)
  let decisionBank:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W prep incoming (1:Fin 4)
  let readyTag:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W readyBank.range readyBank.off readyBank.room readyBank.exit i)
  let decisionTag:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W decisionBank.range decisionBank.off decisionBank.room decisionBank.exit i)
  let readySeed:=phaseSpliceView (0:Fin 28) x
  let decisionSeed:=phaseSpliceView (0:Fin 20) y
  let middle:=run S x readyPaid
  let reachRoom:0+n8≤texActualR6CoreRangeWidthMaterial W 8:=by
    change 0+n8≤W.epochAllLaneModes
    simpa only [Nat.zero_add] using room8
  let stop8:Fin n8:=⟨n8-1,by omega⟩
  have outputs:=texActualSelectedFirstPostOutputNonreturnMaterial (q:=q) W hk hOrder 44 78 reachRoom stop8 prep incoming
  have readySafe:∀i,readyTag i≠returned:=by
    intro i h
    exact outputs.2.2.1 i (texActualEpochSentinelOldModeInjectiveMaterial opening closing h)
  have decisionSafe:∀i,decisionTag i≠returned:=by
    intro i h
    exact outputs.2.2.2 i (texActualEpochSentinelOldModeInjectiveMaterial opening closing h)
  have localFields:=texActualSelectedFirstReadyDecisionOriginalFieldsRunMaterial hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc blank prep rfl
  have readyFields:=texActualMeasuredMountedOriginalFieldsAndProperMaterial S prep.ready x readySeed readyTag returned readyPaid Aobs Bobs
    readyReplay (fun t _=> (localFields.1 readySeed t).1) (fun t _=> (localFields.1 readySeed t).2) readySafe
  have decisionFields:=texActualMeasuredMountedOriginalFieldsAndProperMaterial S prep.decision middle decisionSeed decisionTag returned decisionPaid Aobs Bobs
    decisionReplay (fun t _=> (localFields.2 decisionSeed t).1) (fun t _=> (localFields.2 decisionSeed t).2) decisionSafe
  exact texActualAdjacentOriginalFieldsAndProperJoinMaterial S x middle readyPaid decisionPaid Aobs Bobs returned rfl readyFields decisionFields

end TwoTapes.Physical.Preparation
