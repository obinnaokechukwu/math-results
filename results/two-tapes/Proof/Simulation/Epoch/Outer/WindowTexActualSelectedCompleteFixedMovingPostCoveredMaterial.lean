module
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualR6EpochSentinelCueOnlyMovingPostCoveredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

noncomputable def texActualSelectedCompleteFixedMovingPostPreRestMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat) :=
  let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
  let b:=UnitRulerB X.base
  let A:=2*TexSelectedAllocatorFullA X.C.p a
  let BSize:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b
  let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
  let gr:=texEpochRecordGuidePos X.C.hPositive
  let low:=fun w:Fin A=>rulerLowBit (texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA w)
  let high:=fun w:Fin A=>rulerHighBit (texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA w)
  let slotLow:=fun w:Fin A=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive w))
  let parentRight:=fun w:Fin BSize=>decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w=(1:Fin 2))
  let loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
  let hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
  let ha0:=X.A.ha0
  let hN:=X.A.hN
  let hw:=X.A.hw
  let ha:=X.A.ha
  let hA:=X.A.hA
  let h0:=X.B.h0
  let hc:=X.B.hc
  let hb:=X.B.hb
  let hp:=X.C.pPositive
  let hB:=X.B.hB
  let hd:=X.B.hd
  let hh:=X.B.hh
  let hr:=X.B.hr
  let hg:=X.C.hPositive
  let D:=X.C.D
  let enc:=X.C.E
  let blank:=X.blank
  let baseRest:=texActualSelectedCompleteFixedCoreFallbackMaterial (texActualR6CoreExtraMaterial W) A BSize
  let movingTable:=texActualR6ConcreteMovingEntryTableMaterial hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc
  let incoming:=texActualAllMovingIncomingTableMaterial hk hp hd hh hr hg D enc low high slotLow
  let late:=texActualSelectedEnlargedCompleteLateDirectMaterial W hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg enc blank baseRest
  let body:=texOriginalActualMovingFullReturnTable (K:=K) hk ha0 hN hw ha hA hp hd hh hr hg D enc loB hiB
  let counter:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
  let decision:=texOriginalActualMovingLastDecisionTable (a:=A) counter D hg ⟨0,hk⟩ parentRight
  let returnRest:=texActualR6MovingReturnSuffixMaterial (K:=K) (k:=k) W rfl rfl rfl body decision late
  let entryRest:=texActualR6MovingEntrySuffixMaterial W movingTable returnRest
  let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc blank
  texActualR6MovingPrefixSuffixMaterial W prep incoming entryRest

/-- The once-chosen complete physical program's actual range11 fit and
range12 shift rows. All later measured route choices already reside in
the same literal fixed rest below the bank; no alternative P or
assumed physical execution. -/
theorem texActualSelectedCompleteFixedMovingPostCoveredMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat):
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let b:=UnitRulerB X.base
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let BSize:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
       X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
       X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let gr:=texEpochRecordGuidePos X.C.hPositive
    let _low:=fun w:Fin A=>rulerLowBit (texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA w)
    let _high:=fun w:Fin A=>rulerHighBit (texActualDetectorFixedShortRead X.C.pPositive X.A.ha X.A.hA w)
    let _slotLow:=fun w:Fin A=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive w))
    let _parentRight:=fun w:Fin BSize=>decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w=(1:Fin 2))
    let _loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
    let _hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
    let post:=texActualR6ConcreteMovingPostBanksMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
    let preRest:=texActualSelectedCompleteFixedMovingPostPreRestMaterial X hk K
    let postRest:=texActualR6MovingPostSuffixMaterial W rfl post preRest
    (∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 13),lift (texActualR6CoreModeMaterial 0 W 13 loc)≠zero) ∧
    (∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 13)) x y,
      let cm:=texActualR6CoreModeMaterial 0 W 13 loc
      let z:=texActualR6RangeExtraIndexMaterial W 13 loc
      let row:=postRest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) := by
  intro a b A BSize W pos close S lift zero gr low high slotLow parentRight loB hiB post preRest postRest
  let ha0:=X.A.ha0
  let hN:=X.A.hN
  let hw:=X.A.hw
  let ha:=X.A.ha
  let hA:=X.A.hA
  let h0:=X.B.h0
  let hc:=X.B.hc
  let hb:=X.B.hb
  let hp:=X.C.pPositive
  let hB:=X.B.hB
  let hd:=X.B.hd
  let hh:=X.B.hh
  let hr:=X.B.hr
  let hg:=X.C.hPositive
  let D:=X.C.D
  let enc:=X.C.E
  let blank:=X.blank
  let hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)):=Nat.mul_pos (Nat.mul_pos hb (by decide)) (by decide)
  let hinner:=X.B.hinner
  let blocks:=k+10
  let allLanes:=k*(315+2*k)+10
  let old:Table 0 A BSize:=fun i=>Fin.elim0 i
  let baseRest:=texActualSelectedCompleteFixedCoreFallbackMaterial (texActualR6CoreExtraMaterial W) A BSize
  let T:=texActualSelectedCompleteFixedEpochBanksChoiceMaterial X
  let rootEntry:=texActualR6PreparedModeMaterial 0 W
  let allocatorStop:=texActualSelectedCompleteFixedAllocatorStopChoiceMaterial k K
  let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
  let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
  let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
  let token:=fun w:Fin BSize=>U.token (U.keepB w)
  let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
  let rootLow:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hp
  let workHigh:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) w)))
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
  let incoming:=texActualAllMovingIncomingTableMaterial hk hp hd hh hr hg D enc low high slotLow
  let actualPost:=texActualR6ConcreteMovingPostBanksMaterial hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc
  let late:=texActualSelectedEnlargedCompleteLateDirectMaterial W hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg enc blank baseRest
  let body:=texOriginalActualMovingFullReturnTable (K:=K) hk ha0 hN hw ha hA hp hd hh hr hg D enc loB hiB
  let counter:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
  let decision:=texOriginalActualMovingLastDecisionTable (a:=A) counter D hg ⟨0,hk⟩ parentRight
  let returnRest:=texActualR6MovingReturnSuffixMaterial (K:=K) (k:=k) W rfl rfl rfl body decision late
  let entryRest:=texActualR6MovingEntrySuffixMaterial W movingTable returnRest
  let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc blank
  let actualPreRest:=texActualR6MovingPrefixSuffixMaterial W prep incoming entryRest
  let actualPostRest:=texActualR6MovingPostSuffixMaterial W rfl actualPost actualPreRest
  let fitShift:=texActualR6MovingFitShiftSuffixMaterial W rfl rfl rfl hk hp hd hh hr hg D enc low high slotLow parentRight hiB loB actualPostRest
  let n8:=texActualR6OneLaneCountMaterial k*(k-1+1)+10
  have exactWidth:n8=allLanes:=texActualSelectedDistinctHighAllLanePrefixWidthMaterial k hk
  have np8:0<n8:=by rw [exactWidth]; exact Nat.zero_lt_succ (k*(315+2*k)+9)
  have room8:n8≤W.epochAllLaneModes:=by rw [exactWidth]; rfl
  let bank8:=texActualSelectedAllLanePhysicalTableMaterial hk ha0 hN hw ha hA hp hb hB hd hh hr D hg enc blank
  let hOrder:13≤W.epochAllLaneModes:=texActualFirstOrderAllLaneRoomMaterial k hk
  let order:=texActualSelectedFirstOrderTableMaterial hk D hg hp ha hA hd hh hr enc
  let fallback:=texActualR6AllLanePhysicalRestMaterial W np8 room8 bank8 fitShift
  let rest:=texActualR6FirstOrderPrefixSuffixMaterial W hOrder order fallback
  let local79:=texActualFirstReturnSelectedCue79TableMaterial hk D hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
  let firstOrderEntry:=texActualR6FirstOrderEntryMaterial 0 W hOrder
  let restDirect:=texActualR6Cue79ReturnDirectMaterial W hk local79 (44:Fin 79) (78:Fin 79) firstOrderEntry rest
  let next:=texActualR6Cue79ReturnEmbedIndexMaterial W hk 0
  let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg hk D enc
  let resetPut:=texActualFirstReturnRepaintPutMaterial ha0 hN hw ha hA hp
  let bBits:=texActualFirstReturnSelectedBShortBitsMaterial hb hp hB hd hr hg
  let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=X.C.p) (a:=a) hN hw ha hA hp
  let resetLoB:=fun w:Fin BSize=>rulerLowBit (bBits w)
  let resetHiB:=fun w:Fin BSize=>rulerHighBit (bBits w)
  let resetLowA:=fun w:Fin A=>rulerLowBit (aBits w)
  let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
  let direct:=texActualR6FirstResetDirectMaterial W resetPut resetLoB resetHiB resetLowA next restDirect
  let movingEntry:Fin W.movingCopy:=⟨0,by change 0<texOriginalActualMovingFullReturnCount K k+20; exact Nat.zero_lt_succ (_+19)⟩
  have samePost:post=actualPost:=rfl
  have samePre:preRest=actualPreRest:=rfl
  have sameRest:postRest=actualPostRest:=by
    change texActualR6MovingPostSuffixMaterial W rfl post preRest=_
    rw [samePost,samePre]
  rw [sameRest]
  exact texActualR6EpochSentinelCueOnlyMovingPostCoveredMaterial W rfl rfl rfl rfl np8 room8 bank8 hOrder order hk hp hd hh hr hg D enc
    low high slotLow parentRight hiB loB old full allocatorStop oldA H B C actualPost direct actualPreRest repaintStart movingEntry token T rootEntry home rootLow

end TwoTapes.Physical.Preparation
