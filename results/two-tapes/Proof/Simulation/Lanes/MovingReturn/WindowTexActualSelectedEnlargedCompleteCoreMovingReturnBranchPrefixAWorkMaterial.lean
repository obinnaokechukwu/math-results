module
public import WindowTexActualMovingReturnDecisionRetagBranchMaterial
public import WindowTexActualSelectedEnlargedCompleteCueCoreMaterial
public import WindowTexActualR6EpochSentinelCueOnlyMovingReturnQuietWorkMaterialAndReplay
public import WindowTexActualMovingFullReturnARowCustodyMaterial
public import WindowTexActualMovingDecisionARowCustodyMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual same chosen complete fixed controller moving return body and measured decision, preserving exact selected local tape and global quiet Work. Same producing route to fit or last. -/
theorem texActualSelectedEnlargedCompleteCoreMovingReturnBranchPrefixAWorkMaterial {q a b p h g k K opening closing:Nat}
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
      (x:Configuration Q A BSize) (c:Configuration (texOriginalActualMovingFullReturnCount K k) A BSize) (bodyPaid decisionPaid:Nat),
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
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let parentRight:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    let loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let body:=texOriginalActualMovingFullReturnTable (K:=K) hk ha0 hN hw ha hA hp hd hh hr hg D enc loB hiB
    let decision:=texOriginalActualMovingLastDecisionTable (a:=A) F D hg ⟨0,hk⟩ parentRight
    let count:=texOriginalActualMovingFullReturnCount K k
    let bodyRoom:=texActualR6MovingReturnBodyRoomMaterial W (rfl:W.movingCopy=count+20)
    let bodyExit:=texActualR6MovingReturnExitMaterial q W (rfl:W.movingCopy=count+20)
    let bodyOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 10 0 bodyRoom bodyExit i)
    let seed:=texActualMovingRetagCfgMaterial bodyOut c
    let decisionLocal:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 (phaseSpliceView (0:Fin 2) (run body c bodyPaid)))
    let y:=run decision decisionLocal decisionPaid
    let paid:=bodyPaid+decisionPaid
    seed=x →
    (∀ t<bodyPaid,(run body c t).state≠texOriginalActualMovingFullReturnPositiveStop K k ∧
      (run body c t).state≠texOriginalActualMovingFullReturnNegativeStop K k) →
    ((run body c bodyPaid).state=texOriginalActualMovingFullReturnPositiveStop K k ∨
      (run body c bodyPaid).state=texOriginalActualMovingFullReturnNegativeStop K k) →
    (∀ t≤bodyPaid,ownsA (run body c t).headA∧ownsB (run body c t).headB) →
    (∀ t<decisionPaid,(run decision decisionLocal t).state≠texOriginalActualMovingOrdinaryStop ∧
      (run decision decisionLocal t).state≠texOriginalActualMovingLastStop) →
    (y.state=texOriginalActualMovingOrdinaryStop ∨ y.state=texOriginalActualMovingLastStop) →
    (∀ t≤decisionPaid,ownsA (run decision decisionLocal t).headA∧ownsB (run decision decisionLocal t).headB) →
    ((run S x paid).state=lift (texActualR6MovingFitModeMaterial q W rfl ⟨0,Nat.mul_pos (by decide : 0<90) (Nat.succ_pos (k-1))⟩) ∨
      (run S x paid).state=lift (texActualR6MovingLastEntryMaterial q W rfl)) ∧
    (run S x paid).tapeA=y.tapeA ∧ (run S x paid).tapeB=y.tapeB ∧
    (run S x paid).headA=y.headA ∧ (run S x paid).headB=y.headB ∧
    (∀ t≤paid,Work t (wrap x)=some (wrap (run S x t),texTwoTapeOriginalQuietReports (run S x) cursor ordinal 0 t)) ∧
    (∀ t≤paid,ownsA (run S x t).headA∧ownsB (run S x t).headB) ∧
    (run S x paid).state=(if y.state=texOriginalActualMovingOrdinaryStop then
      lift (texActualR6MovingFitModeMaterial q W rfl ⟨0,Nat.mul_pos (by decide : 0<90) (Nat.succ_pos (k-1))⟩)
      else lift (texActualR6MovingLastEntryMaterial q W rfl)) ∧
    (∀ t≤paid,∀ z,consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp ((run S x t).tapeA z))=
      consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA z))) :=by
  intro blocks allLanes ingress W A BSize Q old baseRest T rootEntry blank blankWord x c bodyPaid decisionPaid
    allocatorStop home rootLow workHigh gr raw base U V read token put unit launch
    core lift zero returned code prod live done S P wrap Work F parentRight loB hiB body decision count bodyRoom bodyExit bodyOut seed
    decisionLocal y paid seedEq bodyEarly bodyHit bodyVisits decisionEarly decisionHit decisionVisits
  let movingTable:=texActualR6ConcreteMovingEntryTableMaterial hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc
  let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
  let full:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks rawFull
      (fun w:Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) w))))
  let oldA:=texActualParkedASeekMaterial (b:=BSize) (fun w:Fin A=>home (stationarySlotOld (by decide:0<2) w)) .reverse
  let H:=texRefinedActualPostAllocatorRightCornerTable (a:=A) hiB
  let longLo:=fun w:Fin A=>rulerLowBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide:0<2) w)))
  let longHi:=fun w:Fin A=>rulerHighBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide:0<2) w)))
  let shortLo:=fun w:Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) w)))
  let B:=texRefinedActualReverseTwoSidedBpBank hg h0 hc hb hp hB hd hr blocks longLo longHi shortLo workHigh
  let low:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let high:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let incoming:=texActualAllMovingIncomingTableMaterial hk hp hd hh hr hg D enc low high slotLow
  let post:=texActualR6ConcreteMovingPostBanksMaterial hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc
  let late:=texActualSelectedEnlargedCompleteLateDirectMaterial W hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg enc blank baseRest
  let returnRest:=texActualR6MovingReturnSuffixMaterial (K:=K) (k:=k) W rfl rfl rfl body decision late
  let entryRest:=texActualR6MovingEntrySuffixMaterial W movingTable returnRest
  let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc blank
  let preRest:=texActualR6MovingPrefixSuffixMaterial W prep incoming entryRest
  let postRest:=texActualR6MovingPostSuffixMaterial W rfl post preRest
  let fitShift:=texActualR6MovingFitShiftSuffixMaterial W rfl rfl rfl hk hp hd hh hr hg D enc low high slotLow parentRight hiB loB postRest
  let n8:=texActualR6OneLaneCountMaterial k*(k-1+1)+10
  have exactWidth:n8=allLanes:=texActualSelectedDistinctHighAllLanePrefixWidthMaterial k hk
  have np8:0<n8:=by
    rw [exactWidth]
    exact Nat.zero_lt_succ (k*(315+2*k)+9)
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
  have actual:=texActualR6EpochSentinelCueOnlyMovingReturnQuietWorkMaterialAndReplay W rfl rfl rfl rfl rfl
    np8 room8 bank8 hOrder order hk hp hd hh hr hg D enc low high slotLow parentRight hiB loB old full allocatorStop oldA H B C post prep incoming
    movingTable body decision direct late repaintStart token T rootEntry home rootLow c bodyPaid decisionPaid bodyEarly bodyHit ownsA ownsB bodyVisits
    decisionEarly decisionHit decisionVisits launch workHigh unit (0:Fin 1) source coins ordinal coin cursor latch
  let decisionRoom:=texActualR6MovingReturnDecisionRoomMaterial W (rfl:W.movingCopy=count+20)
  let decisionExit:=texActualR6MovingReturnDecisionExitMaterial q W (rfl:texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (rfl:W.movingWrite=112+(k+116)*(k-1+1))
  let decisionOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 10 count decisionRoom decisionExit i)
  let finish:=texActualMovingRetagCfgMaterial decisionOut y
  have eq:run S seed paid=finish:=actual.2.1
  rw [seedEq] at eq
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [eq]
    exact actual.2.2.2.1
  · exact congrArg Configuration.tapeA eq
  · exact congrArg Configuration.tapeB eq
  · exact congrArg Configuration.headA eq
  · exact congrArg Configuration.headB eq
  · intro t ht
    have h:Work t (wrap seed)=some (wrap (run S seed t),texTwoTapeOriginalQuietReports (run S seed) cursor ordinal 0 t):=actual.1 t ht
    rw [seedEq] at h
    exact h
  · intro t ht
    have h:ownsA (run S seed t).headA∧ownsB (run S seed t).headB:=actual.2.2.1 t ht
    rw [seedEq] at h
    exact h
  · calc
      (run S x paid).state=decisionOut y.state:=congrArg Configuration.state eq
      _= _:=texActualMovingReturnDecisionRetagBranchMaterial (q:=q) (opening:=opening) (closing:=closing) W
        (rfl:W.movingCopy=count+20) rfl rfl y.state decisionHit
  · let obs:=fun w:Fin A=>consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    have bodyFields:=texActualARowObserverRunMaterial body obs
      (texActualMovingFullReturnARowCustodyMaterial (K:=K) hk ha0 hN hw ha hA hp hd hh hr hg D enc loB hiB) c
    have decisionFields:=texActualARowObserverRunMaterial decision id
      (texActualMovingDecisionARowCustodyMaterial (a:=A) F D hg (⟨0,hk⟩:Fin k) parentRight) decisionLocal
    have cA:c.tapeA=x.tapeA:=congrArg Configuration.tapeA seedEq
    intro t ht z
    by_cases first:t≤bodyPaid
    · have replay:=congrArg Configuration.tapeA (actual.2.2.2.2.1 t first)
      change (run S seed t).tapeA=(run body c t).tapeA at replay
      rw [seedEq] at replay
      change obs ((run S x t).tapeA z)=obs (x.tapeA z)
      rw [replay]
      exact (bodyFields t z).trans (congrArg obs (congrFun cA z))
    · let i:=t-bodyPaid
      have date:bodyPaid+i=t:=by dsimp only [i]; omega
      have bound:i≤decisionPaid:=by
        have h:bodyPaid+i≤bodyPaid+decisionPaid:=by rw [date]; exact ht
        exact Nat.le_of_add_le_add_left h
      have replay:=congrArg Configuration.tapeA (actual.2.2.2.2.2 i bound)
      change (run S seed (bodyPaid+i)).tapeA=(run decision decisionLocal i).tapeA at replay
      rw [seedEq,date] at replay
      change obs ((run S x t).tapeA z)=obs (x.tapeA z)
      rw [replay]
      have held: (run decision decisionLocal i).tapeA z=(run body c bodyPaid).tapeA z:=decisionFields i z
      rw [held]
      exact (bodyFields bodyPaid z).trans (congrArg obs (congrFun cA z))

end TwoTapes.Physical.Preparation
