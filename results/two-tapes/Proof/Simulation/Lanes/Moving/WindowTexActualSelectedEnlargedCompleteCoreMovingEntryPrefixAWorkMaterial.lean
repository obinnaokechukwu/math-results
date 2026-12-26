module
public import WindowTexActualSelectedEnlargedCompleteCueCoreMaterial
public import WindowTexActualR6EpochSentinelCueOnlyMovingEntryQuietWorkMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial
public import WindowTexActualMovingSaverEntryARowsMaterial
public import WindowTexActualMovingARowObserverMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual reached moving sibling entry in the one complete chosen fixed controller. Exact measured 26-mode branch, no future child execution. The producing terminal is the actual prepared or zero launch on the same tick. -/
theorem texActualSelectedEnlargedCompleteCoreMovingEntryPrefixAWorkMaterial {q a b p h g k K opening closing:Nat}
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
      (x:Configuration Q A BSize) (seed y:Configuration 26 A BSize) (paid:Nat),
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k (texOriginalActualMovingFullReturnCount K k+20)
      (texActualDetectorAllFitCount k) (texOriginalActualAllSuccessfulShiftCount k) (112+(k+116)*(k-1+1)) allLanes ingress
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let rootLow:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hp
    let workHigh:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) w)))
    let gr:=texEpochRecordGuidePos hg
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
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let wrap (z:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) z (0:Fin 1) ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let movingTable:=texActualR6ConcreteMovingEntryTableMaterial hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc
    seed=phaseSpliceView (0:Fin 26) x → y=run movingTable seed paid →
    x.state=lift (texActualR6MovingChildEntryModeMaterial q W) →
    (∀ t<paid,(run movingTable seed t).state≠texOriginalActualMovingPositiveEntryStop∧
      (run movingTable seed t).state≠texOriginalActualMovingZeroEntryStop) →
    (y.state=texOriginalActualMovingPositiveEntryStop∨y.state=texOriginalActualMovingZeroEntryStop) →
    (∀ t≤paid,ownsA (run movingTable seed t).headA∧ownsB (run movingTable seed t).headB) →
    (run S x paid).state=lift (texActualR6MovingEntryOutputMaterial q W y.state)  ∧
    (run S x paid).tapeA=y.tapeA  ∧  (run S x paid).tapeB=y.tapeB  ∧  (run S x paid).headA=y.headA  ∧  (run S x paid).headB=y.headB  ∧
    (∀ t≤paid,Work t (wrap x)=some (wrap (run S x t),texTwoTapeOriginalQuietReports (run S x) cursor ordinal 0 t))  ∧
    (∀ t≤paid,ownsA (run S x t).headA ∧ ownsB (run S x t).headB) ∧
    (∀ t≤paid,(run S x t).tapeA=x.tapeA) := by
  intro blocks allLanes ingress W A BSize Q old baseRest T rootEntry blank blankWord x seed y paid
    allocatorStop home rootLow workHigh gr raw base U V read token put unit launch
    core lift zero returned code prod live done S P wrap Work movingTable seedPose endEq mode early _stop visits
  let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
  let full:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks rawFull
      (fun w:Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) w))))
  let oldA:=texActualParkedASeekMaterial (b:=BSize) (fun w:Fin A=>home (stationarySlotOld (by decide:0<2) w)) .reverse
  let hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
  let loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
  let H:=texRefinedActualPostAllocatorRightCornerTable (a:=A) hiB
  let longLo:=fun w:Fin A=>rulerLowBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide:0<2) w)))
  let longHi:=fun w:Fin A=>rulerHighBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide:0<2) w)))
  let shortLo:=fun w:Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) w)))
  let B:=texRefinedActualReverseTwoSidedBpBank hg h0 hc hb hp hB hd hr blocks longLo longHi shortLo workHigh
  let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
  let parentRight:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
  let low:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let high:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let incoming:=texActualAllMovingIncomingTableMaterial hk hp hd hh hr hg D enc low high slotLow
  let post:=texActualR6ConcreteMovingPostBanksMaterial hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc
  let late:=texActualSelectedEnlargedCompleteLateDirectMaterial W hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg enc blank baseRest
  let body:=texOriginalActualMovingFullReturnTable (K:=K) hk ha0 hN hw ha hA hp hd hh hr hg D enc loB hiB
  let decision:=texOriginalActualMovingLastDecisionTable (a:=A) F D hg ⟨0,hk⟩ parentRight
  let returnRest:=texActualR6MovingReturnSuffixMaterial (K:=K) (k:=k) W rfl rfl rfl body decision late
  let entryRest:=texActualR6MovingEntrySuffixMaterial W movingTable returnRest
  let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc blank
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
  let movingEntry:Fin W.movingCopy:=⟨0,by change 0<texOriginalActualMovingFullReturnCount K k+20; exact (by decide : 0<20).trans_le (Nat.le_add_left 20 _)⟩
  let output:=fun i:Fin 26=>lift (texActualR6MovingEntryOutputMaterial q W i)
  have mode0:output seed.state=x.state:=by
    rw [seedPose]
    change lift (texActualR6MovingEntryOutputMaterial q W (0:Fin 26))=x.state
    exact mode.symm
  have seedEq:texActualMovingRetagCfgMaterial output seed=x:=
    texActualRetagCfgOfFieldsMaterial output seed x mode0 (congrArg Configuration.tapeA seedPose) (congrArg Configuration.tapeB seedPose)
      (congrArg Configuration.headA seedPose) (congrArg Configuration.headB seedPose)
  have physics:=texActualR6EpochSentinelCueOnlyMovingEntryPaidMaterial W rfl rfl rfl rfl
    np8 room8 bank8 hOrder order hk hp hd hh hr hg D enc low high slotLow parentRight hiB loB old full allocatorStop oldA H B C post prep incoming movingTable direct returnRest
    repaintStart movingEntry token T rootEntry home rootLow seed paid early
  have quiet:=texActualR6EpochSentinelCueOnlyMovingEntryQuietWorkMaterial W rfl rfl rfl rfl
    np8 room8 bank8 hOrder order hk hp hd hh hr hg D enc low high slotLow parentRight hiB loB old full allocatorStop oldA H B C post prep incoming movingTable direct returnRest
    repaintStart movingEntry token T rootEntry home rootLow seed paid early launch workHigh unit (0:Fin 1) source coins ordinal coin cursor latch
  have replay (t:Nat)(ht:t≤paid):run S x t=texActualMovingRetagCfgMaterial output (run movingTable seed t):=by
    have actual:=physics.1 t ht
    change run S (texActualMovingRetagCfgMaterial output seed) t=texActualMovingRetagCfgMaterial output (run movingTable seed t) at actual
    rw [seedEq] at actual
    exact actual
  have eq:=replay paid le_rfl
  rw [←endEq] at eq
  refine ⟨congrArg Configuration.state eq,congrArg Configuration.tapeA eq,congrArg Configuration.tapeB eq,
    congrArg Configuration.headA eq,congrArg Configuration.headB eq,?_,?_,?_⟩
  · intro t ht
    have h:=quiet.1 t ht
    change Work t (wrap (texActualMovingRetagCfgMaterial output seed))=some
      (wrap (texActualMovingRetagCfgMaterial output (run movingTable seed t)),
      texTwoTapeOriginalQuietReports (run S (texActualMovingRetagCfgMaterial output seed)) cursor ordinal 0 t) at h
    rw [seedEq,←replay t ht] at h
    exact h
  · intro t ht
    rw [replay t ht]
    exact visits t ht
  · intro t ht
    have row:TexActualARowObserverMaterial movingTable id:=
      texActualMovingEntryARowsMaterial hp hd hh hr hg D enc parentRight slotLow
    have h:=texActualARowObserverRunMaterial movingTable id row seed t
    funext z
    rw [replay t ht]
    change (run movingTable seed t).tapeA z=x.tapeA z
    exact (h z).trans (congrFun (congrArg Configuration.tapeA seedPose) z)

end TwoTapes.Physical.Preparation
