module
public import WindowTexActualSelectedEnlargedCompleteCueCoreMaterial
public import WindowTexActualR6EpochSentinelCueOnlyDecisionMeasuredWorkFromReceiptMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualSelectedFirstReadyDecisionOriginalFieldsRunMaterial
public import WindowTexActualSelectedAnyMovingDecisionAtReachedMaterial
public import WindowTexActualSelectedEnlargedCompleteCoreCurrentDecisionWorkMaterial
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualSelectedCompleteFixedMovingNextDecisionFromReachedMaterial
public import WindowTexActualMovingSuccessContinuationPacketCompactMaterial
public import WindowTexActualMovingSuccessNextBChartMaterial
public import WindowTexActualMovingSuccessCorridorCoordinatesMaterial
public import WindowTexActualMovingSuccess49PhysicalPacketMaterial
public import WindowTexActualMovingObservedQuietPrefixMaterial
public import WindowTexActualMovingSuccessContinuationPacketOfReadOnlyDecisionMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual adjacent ready28 and decision20 mounts, specialized
to the single literal complete corrected enlarged core. These
measured local inputs are on the exact same attained configuration;
the chosen global S and P are definitionally that core and its
ordinary selected epoch sentinel, not an older physical program. -/
theorem texActualSelectedEnlargedCompleteCoreCurrentDecisionObservedPrefixMaterial {q a b p h g k K opening closing:Nat}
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
      (x:Configuration Q A BSize) (decisionPaid:Nat) (last:Bool),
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
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let _wrap (z:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) z (0:Fin 1) ordinal coin cursor latch
    let _Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc blank
    let z:=run prep.decision (phaseSpliceView (0:Fin 20) x) decisionPaid
    x.state=lift (texActualR6MovingCurrentDecisionModeMaterial q W) →
    (∀ t<decisionPaid,(run prep.decision (phaseSpliceView (0:Fin 20) x) t).state≠(15:Fin 20) ∧
      (run prep.decision (phaseSpliceView (0:Fin 20) x) t).state≠(19:Fin 20)) →
    z.state=(if last then (19:Fin 20) else 15) →
    (∀ t≤decisionPaid,ownsA (run prep.decision (phaseSpliceView (0:Fin 20) x) t).headA∧
      ownsB (run prep.decision (phaseSpliceView (0:Fin 20) x) t).headB) →
    let Aobs:=fun w=>consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    let Bobs:=texActualHeaderDigitObserveMaterial hd hr gr
    ∀t≤decisionPaid,(∀z,Aobs ((run S x t).tapeA z)=Aobs (x.tapeA z)) ∧
      (∀z,Bobs ((run S x t).tapeB z)=Bobs (x.tapeB z)) ∧ (run S x t).state≠returned :=by
  intro blocks allLanes ingress W A BSize Q old baseRest T rootEntry blank blankWord x decisionPaid last
    rawFull full allocatorStop home rootLow workHigh oldA gr hiB loB H longLo longHi shortLo B raw base U V read token put unit launch
    core lift zero returned code prod live done S P wrap Work prep z mode early decisionStop visits Aobs Bobs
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
  have mounted:=texActualR6EpochSentinelCueOnlyDecisionMeasuredWorkFromReceiptMaterial W rfl rfl rfl rfl hk hp hd hh hr hg D enc
    low high slotLow parentRight hiB loB old full allocatorStop oldA H B C post prep incoming direct entryRest np8 room8 bank8 hOrder order
    repaintStart movingEntry token T rootEntry home rootLow x decisionPaid ownsA ownsB last early decisionStop visits
    launch workHigh unit (0:Fin 1) source coins ordinal coin cursor latch mode
  let localSeed:=phaseSpliceView (0:Fin 20) x
  let bank:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W prep incoming (1:Fin 4)
  let output:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W bank.range bank.off bank.room bank.exit i)
  have replay:∀t≤decisionPaid,run S x t=texActualMovingRetagCfgMaterial output (run prep.decision localSeed t):=mounted.1
  have localFields:=(texActualSelectedFirstReadyDecisionOriginalFieldsRunMaterial hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc blank prep rfl).2 localSeed
  have mf:=texActualR6MovingDecisionDescriptorModesMaterial (q:=q) W prep incoming localSeed rfl decisionPaid last early decisionStop
  have inj:=texActualEpochSentinelOldModeInjectiveMaterial (q:=q+texActualR6CoreExtraMaterial W) opening closing
  intro t ht
  have exactRun:=replay t ht
  have observed:=localFields t
  refine ⟨?_,?_,?_⟩
  · intro z; rw [exactRun]; exact observed.1 z
  · intro z; rw [exactRun]; exact observed.2 z
  · intro eq
    by_cases prior:t<decisionPaid
    · have erased:=congrArg Configuration.state exactRun
      rw [eq] at erased
      have modeEq:texActualR6MovingRangeSubRetagMaterial q W bank.range bank.off bank.room bank.exit (run prep.decision localSeed t).state=
          texActualR6ReturnedModeMaterial q W:=inj erased.symm
      unfold texActualR6MovingRangeSubRetagMaterial at modeEq
      rw [mf.2.2 t prior] at modeEq
      unfold texActualR6MovingRangeSubModeMaterial at modeEq
      exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 9 (by decide) _).2.1 modeEq
    · have same:t=decisionPaid:=Nat.le_antisymm ht (Nat.le_of_not_gt prior)
      have stopMode:(run S x decisionPaid).state=lift (if last then texActualR6MovingIncomingModeMaterial q W else texActualR6MovingSaverModeMaterial q W):=mounted.2.1
      rw [same,stopMode] at eq
      have modeEq:(if last then texActualR6MovingIncomingModeMaterial q W else texActualR6MovingSaverModeMaterial q W)=
          texActualR6ReturnedModeMaterial q W:=inj eq
      split at modeEq
      · unfold texActualR6MovingIncomingModeMaterial at modeEq
        exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 16 (by decide) _).2.1 modeEq
      · unfold texActualR6MovingSaverModeMaterial at modeEq
        exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 9 (by decide) _).2.1 modeEq

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual now-reached next-decision mode after success49,
from its real index/ruler/guide fields. Pays the actual decision20
once, returns a live saver or actual last incoming mode, retaining
both measured tapes. -/
theorem texActualSelectedCompleteFixedMovingNextDecisionObservedPrefixMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s j:Nat) (positive:0<s) (Kroom:8≤K) (live:j<2^texShortScale s) (A1 Bp:Int)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB:Int→ Prop):
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let b:=UnitRulerB X.base
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let BSize:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let Q:=0+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial pos.count close.count+1
    let S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let _zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let _wrap (z:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) z (0:Fin 1) ordinal coin cursor latch
    let _Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let gr:=texEpochRecordGuidePos X.C.hPositive
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr)
    let guide:=fun w:Fin BSize=>decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w=1)
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let W0:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let Bc:=W0+Int.ofNat ((k+10+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let H:=W0+Int.ofNat (6*m)
    let Aj:=A1+Int.ofNat (j*(K*m))
    ∀ reached:Configuration Q A BSize,
    reached.state=lift (texActualR6MovingCurrentDecisionModeMaterial 0 W) → reached.headA=Aj → reached.headB=H →
    (∀ z,H≤z → z≤Bc-1 → guide (reached.tapeB z)=decide (z=Bc-1)) →
    (∀ l:Fin k,∀ z,H≤z → z≤Bc-2 → texEpochLaneGuideRead X.C.D X.C.hPositive (reached.tapeB z) l.castSucc=false) →
    (∀ i<u,let w:=reached.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) →
    texSlotCounterValue u (fun i=>F.digit (reached.tapeB (ALo+Int.ofNat i)))=j →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    let d:=((Bc-1)-H).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u
    let scan:=((Bc-2)-H).toNat+1+1
    let paid:=1+d+scan
    let _out:=run S reached paid
    let Aobs:=fun w=>consumedPackedKeepB X.A.ha0 (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive w)
    let Bobs:=texActualHeaderDigitObserveMaterial X.B.hd X.B.hr gr
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    ∀ t≤paid,(∀ z,Aobs ((run S reached t).tapeA z)=Aobs (reached.tapeA z)) ∧
      (∀ z,Bobs ((run S reached t).tapeB z)=Bobs (reached.tapeB z)) ∧ (run S reached t).state≠returned :=by
  intro a b A BSize W pos close Q S P lift zero wrap Work gr F guide L m u W0 Bc ALo H Aj reached mode atA atB right zeroGuide arith index aRect bRect
    d scan paid out Aobs Bobs returned
  let old:Table 0 A BSize:=fun i=>Fin.elim0 i
  let fallback:=texActualSelectedCompleteFixedCoreFallbackMaterial (texActualR6CoreExtraMaterial W) A BSize
  let T:=texActualSelectedCompleteFixedEpochBanksChoiceMaterial X
  let rootEntry:=texActualR6PreparedModeMaterial 0 W
  let hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)):=Nat.mul_pos (Nat.mul_pos X.B.hb (by decide)) (by decide)
  let BcNative:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m)
  let ANative:=BcNative-2-Int.ofNat (u-1)
  have grants:=texActualEnlargedMovingReturnGrantsMaterial s k K j positive Kroom live A1 Bp ownsA ownsB writesA writesB aRect bRect
  have bEq:BcNative=Bc:=grants.2.2.2.2.1
  have aEq:ANative=ALo:=by dsimp only [ANative,ALo]; rw [bEq]
  have rightNative:∀z,H≤z → z≤BcNative-1 → guide (reached.tapeB z)=decide (z=BcNative-1):=by rw [bEq]; exact right
  have zeroNative:∀l:Fin k,∀z,H≤z → z≤BcNative-2 → texEpochLaneGuideRead X.C.D X.C.hPositive (reached.tapeB z) l.castSucc=false:=by rw [bEq]; exact zeroGuide
  have arithNative:∀i<u,let w:=reached.tapeB (ANative+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u):=by rw [aEq]; exact arith
  have indexNative:texSlotCounterValue u (fun i=>F.digit (reached.tapeB (ANative+Int.ofNat i)))=j:=by rw [aEq]; exact index
  have localRun:=texActualSelectedAnyMovingDecisionAtReachedMaterial hk X.C.pPositive X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.B.hB
    X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank reached s K j positive Kroom live A1 Bp ownsA ownsB writesA writesB
    atA atB rightNative zeroNative arithNative indexNative aRect bRect
  let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb
    X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
  let seed:=phaseSpliceView (0:Fin 20) reached
  let nativePaid:=1+(((BcNative-1)-H).toNat+1+(1+((BcNative-1)-1-ANative).toNat+1)+u)+(((BcNative-2)-H).toNat+1+1)
  have billEq:nativePaid=paid:=by dsimp only [nativePaid,paid,d,scan]; rw [bEq,aEq]
  have fields : (∀ t<nativePaid,(run prep.decision seed t).state≠(15:Fin 20)∧(run prep.decision seed t).state≠(19:Fin 20)) ∧
    (run prep.decision seed nativePaid).state=(if j+1=2^u then (19:Fin 20) else 15) ∧ (run prep.decision seed nativePaid).headA=Aj ∧
    (run prep.decision seed nativePaid).headB=H ∧ (run prep.decision seed nativePaid).tapeA=reached.tapeA ∧ (run prep.decision seed nativePaid).tapeB=reached.tapeB ∧
    (∀ t≤nativePaid,ownsA (run prep.decision seed t).headA∧ownsB (run prep.decision seed t).headB) ∧ j<2^u ∧ nativePaid≤(2*(k+10)+3)*m:=localRun
  rw [billEq] at fields
  obtain ⟨early,stop,a,b,tapeA,tapeB,visits,_live,bill⟩:=fields
  have mounted:=texActualSelectedEnlargedCompleteCoreCurrentDecisionObservedPrefixMaterial (K:=K)
    X.C.hPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr hs X.B.hinner X.C.D X.C.E hk
    source coins ordinal coin cursor latch ownsA ownsB old fallback T rootEntry X.blank X.coldB reached paid (decide (j+1=2^u)) mode early
    (by by_cases eq:j+1=2^u <;> simpa [eq] using stop) visits
  exact mounted

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual native success49 and next decision20 at the true
shift output. Exact physical raw fields belong to the same
paid local and global run. -/
theorem texActualSelectedCompleteFixedMovingDecisionAfterSuccess49PacketMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s j:Nat) (positive:0<s) (Kroom:8≤K) (more:j+1<2^texShortScale s) (A1 Bp:Int)
    (center:Fin k→Int) (reverse:Fin k→Bool) (used:Fin k→Nat)
    (vout:TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB:Int→ Prop):
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let b:=UnitRulerB X.base
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let BSize:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let Q:=0+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial pos.count close.count+1
    let S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let _zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let wrap (z:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) z (0:Fin 1) ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let gr:=texEpochRecordGuidePos X.C.hPositive
    let _F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr)
    let _guide:=fun w:Fin BSize=>decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w=1)
    let _loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
    let _hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
    let _nav:=texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let _lane:Fin k:=⟨0,hk⟩
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let W0:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let Bc:=W0+Int.ofNat ((k+10+2)*m)
    let B0:=W0+Int.ofNat ((k+10+1)*m-1)
    let e:=texShortExponent s
    let ALo:=Bc-2-Int.ofNat (u-1)
    let _H:=W0+Int.ofNat (6*m)
    let _saved:=W0+Int.ofNat (7*m+1)
    let Aj:=A1+Int.ofNat (j*(K*m))
    let AjNext:=A1+Int.ofNat ((j+1)*(K*m))
    ∀ returned:Configuration Q A BSize,
    ∀ shift:TexActualMovingShiftedPhysicalPacketCompactMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
      (lift (texActualR6MovingSuccessEntryMaterial 0 W rfl))
      Aj W0 Bc B0 ALo Bp m u e j K center reverse used vout returned,
    ∀ readyPacket:TexActualMovingSuccess49PhysicalPacketMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
      (lift (texActualR6MovingCurrentDecisionModeMaterial 0 W))
      Aj AjNext W0 Bc B0 ALo m u j K shift.out,
    readyPacket.out=run S shift.out readyPacket.successPaid →
    (∀t≤readyPacket.successPaid,Work t (wrap shift.out)=some (wrap (run S shift.out t),texTwoTapeOriginalQuietReports (run S shift.out) cursor ordinal 0 t)) →
    let Aobs:=fun w=>consumedPackedKeepB X.A.ha0 (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive w)
    let Bobs:=texActualHeaderDigitObserveMaterial X.B.hd X.B.hr gr
    let parentReturned:=lift (texActualR6ReturnedModeMaterial 0 W)
    TexActualMovingObservedQuietPrefixMaterial S ownsA ownsB Aobs Bobs parentReturned Bp s shift.out readyPacket.successPaid →
    (∀z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    ∃ packet:TexActualMovingSuccessContinuationPacketCompactMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
      (lift (if j+2=2^u then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W))
      Aj AjNext W0 Bc B0 ALo m u j K shift.out,
      TexActualMovingSuccessContinuationQuietCutMaterial S P source coins ordinal coin cursor latch (0:Fin 1) ownsA ownsB
        packet.successPaid packet.decisionPaid shift.out packet.ready packet.out ∧
      TexActualMovingObservedQuietPrefixMaterial S ownsA ownsB Aobs Bobs parentReturned Bp s shift.out packet.successPaid ∧
      TexActualMovingObservedQuietPrefixMaterial S ownsA ownsB Aobs Bobs parentReturned Bp s packet.ready packet.decisionPaid :=by
  intro a b A BSize W pos close Q S P lift zero wrap Work gr F guide loB hiB nav lane L m u W0 Bc B0 e ALo H saved Aj AjNext
    returned shift readyPacket readyEq successWork Aobs Bobs parentReturned successObs aRect bRect
  let ready:=readyPacket.out
  let decisionPaid:=1+(((Bc-1)-H).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u)+(((Bc-2)-H).toNat+1+1)
  let out:=run S ready decisionPaid
  have nextRight(z:Int)(lo:H≤z)(hi:z≤Bc-1):guide (ready.tapeB z)=decide (z=Bc-1):=
    (readyPacket.guide z).trans (shift.right z lo hi)
  have decided:=texActualSelectedCompleteFixedMovingNextDecisionFromReachedMaterial X hk K source coins s (j+1) positive Kroom more A1 Bp ordinal coin cursor latch
    ownsA ownsB writesA writesB ready readyPacket.state readyPacket.poseA readyPacket.poseB nextRight readyPacket.zero readyPacket.arith readyPacket.count aRect bRect
  obtain ⟨outMode,outA,outB,outTapeA,outTapeB,decisionWork,decisionVisits,decisionBill⟩:=decided
  let nextMode:=lift (if j+2=2^u then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W)
  have outState:out.state=nextMode:=outMode
  let packet:=texActualMovingSuccessContinuationPacketOfReadOnlyDecisionMaterial
    (fun v=>texActualDetectorRawBLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E (stationarySlotOld gr v))
    (texEpochIncomingSlotDatum X.C.pPositive X.C.E)
    (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive)
    (texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA)
    (texEpochRecordLeftRead X.C.hPositive) (texEpochLaneGuideRead X.C.D X.C.hPositive) guide
    F.lo F.hi F.digit
    (fun w=>unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
    texEpochSlotOneWindowCap (stationarySlotPayload (by decide:0<2))
    (lift (texActualR6MovingCurrentDecisionModeMaterial 0 W)) nextMode Aj AjNext W0 Bc B0 ALo m u j K shift.out
    readyPacket out decisionPaid rfl outTapeA outTapeB outState outA outB decisionBill
  have observed:=texActualSelectedCompleteFixedMovingNextDecisionObservedPrefixMaterial X hk K source coins s (j+1) positive Kroom more A1 Bp ordinal coin cursor latch
    ownsA ownsB writesA writesB ready readyPacket.state readyPacket.poseA readyPacket.poseB nextRight readyPacket.zero readyPacket.arith readyPacket.count aRect bRect
  have decisionObs:TexActualMovingObservedQuietPrefixMaterial S ownsA ownsB Aobs Bobs parentReturned Bp s ready decisionPaid:=
    ⟨decisionVisits,fun t ht=> (observed t ht).1,fun t ht i _=>(observed t ht).2.1 (Bp+Int.ofNat i),fun t ht=>(observed t ht).2.2⟩
  exact ⟨packet,⟨readyEq,rfl,successWork,decisionWork,successObs.visits,decisionVisits⟩,successObs,decisionObs⟩

end TwoTapes.Physical.Preparation
