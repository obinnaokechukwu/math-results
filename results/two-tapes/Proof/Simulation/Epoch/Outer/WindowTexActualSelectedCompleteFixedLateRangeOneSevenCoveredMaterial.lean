module
public import WindowTexActualR6MovingPrefixThroughLaterSuffixMaterial
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualR6CoreDirectPhysicalExactRowMaterial
public import WindowTexActualR6MovingPrefixSuffixBeforeNineMaterial
public import WindowTexActualR6MovingPostSuffixOutsideMaterial
public import WindowTexActualR6MovingReturnSuffixRowsMaterial
public import WindowTexActualR6MovingEntrySuffixMaterial
public import WindowTexActualR6EpochSentinelCueOnlyMovingFitShiftRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The once-chosen complete physical program's actual range11 fit and
range12 shift rows. All later measured route choices already reside in
the same literal fixed rest below the bank; no alternative P or
assumed physical execution. -/
theorem texActualSelectedCompleteFixedLateRangeOneSevenCoveredMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (i:Fin 23) (range:i=(1:Fin 23)∨i=(7:Fin 23)) :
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
    let baseFallback:=texActualSelectedCompleteFixedCoreFallbackMaterial (texActualR6CoreExtraMaterial W) A BSize
    let lateChosen:=texActualSelectedEnlargedCompleteLateDirectMaterial W hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.E X.blank baseFallback
    (∀ loc:Fin (texActualR6CoreRangeWidthMaterial W i.val),lift (texActualR6CoreModeMaterial 0 W i loc)≠zero) ∧
    (∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W i.val)) x y,
      let cm:=texActualR6CoreModeMaterial 0 W i loc
      let z:=texActualR6RangeExtraIndexMaterial W i loc
      let row:=lateChosen z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) := by
  intro a b A BSize W pos close S lift zero gr low high slotLow parentRight loB hiB baseFallback lateChosen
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
  let post:=texActualR6ConcreteMovingPostBanksMaterial hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc
  let late:=texActualSelectedEnlargedCompleteLateDirectMaterial W hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg enc blank baseRest
  let body:=texOriginalActualMovingFullReturnTable (K:=K) hk ha0 hN hw ha hA hp hd hh hr hg D enc loB hiB
  let counter:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
  let decision:=texOriginalActualMovingLastDecisionTable (a:=A) counter D hg ⟨0,hk⟩ parentRight
  let returnRest:=texActualR6MovingReturnSuffixMaterial (K:=K) (k:=k) W rfl rfl rfl body decision late
  let entryRest:=texActualR6MovingEntrySuffixMaterial W movingTable returnRest
  let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc blank
  let preRest:=texActualR6MovingPrefixSuffixMaterial W prep incoming entryRest
  let postRest:=texActualR6MovingPostSuffixMaterial W rfl post preRest
  let fitShift:=texActualR6MovingFitShiftSuffixMaterial W rfl rfl rfl hk hp hd hh hr hg D enc low high slotLow parentRight hiB loB postRest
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
  have loI:0<i.val:=by
    rcases range with h|h <;> rw [h] <;> decide
  have hiI:i.val<8:=by
    rcases range with h|h <;> rw [h] <;> decide
  have not5:i.val≠5:=by
    rcases range with h|h <;> rw [h] <;> decide
  have not6:i.val≠6:=by
    rcases range with h|h <;> rw [h] <;> decide
  let entry:=texActualR6FirstIngressEntryMaterial W rfl
  let suffix:=texActualR6FirstIngressSuffixMaterial W rfl C rest
  let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B entry direct suffix repaintStart movingEntry
  have liftInj:=texActualEpochSentinelOldModeInjectiveMaterial (q:=0+texActualR6CoreExtraMaterial W) pos.count close.count
  constructor
  · intro loc eq
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial 0 W i (by omega) loc).2.2.2.2 (liftInj eq)
  · intro loc x y cm z row
    have zv:z.val=texActualR6CoreOffsetMaterial W i.val+loc.val:=rfl
    have ahead (j:Nat)(hj:8≤j):z.val<texActualR6CoreOffsetMaterial W j:=by
      have sep:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) i.val j (by omega)
      change texActualR6CoreOffsetMaterial W i.val+texActualR6CoreRangeWidthMaterial W i.val≤texActualR6CoreOffsetMaterial W j at sep
      have inside:=loc.isLt
      omega
    have resetRoom:((3+(W.slotFactor+1))+7)≤texActualR6CoreRangeWidthMaterial W 5:=by
      change ((3+(W.slotFactor+1))+7)≤3+(W.slotFactor+11)+3
      omega
    have cueRoom:79≤texActualR6CoreRangeWidthMaterial W 6:=by
      change 79≤70+11*k
      omega
    have o5:z.val<texActualR6CoreOffsetMaterial W 5∨texActualR6CoreOffsetMaterial W 5+((3+(W.slotFactor+1))+7)≤z.val:=by
      have outside:=texActualR6RangeExtraOutsideOtherMaterial W i 5 not5 loc
      change z.val<texActualR6CoreOffsetMaterial W 5∨texActualR6CoreOffsetMaterial W 5+texActualR6CoreRangeWidthMaterial W 5≤z.val at outside
      rcases outside with before|after
      · exact Or.inl before
      · exact Or.inr ((Nat.add_le_add_left resetRoom _).trans after)
    have o6:z.val<texActualR6CoreOffsetMaterial W 6∨texActualR6CoreOffsetMaterial W 6+79≤z.val:=by
      have outside:=texActualR6RangeExtraOutsideOtherMaterial W i 6 not6 loc
      change z.val<texActualR6CoreOffsetMaterial W 6∨texActualR6CoreOffsetMaterial W 6+texActualR6CoreRangeWidthMaterial W 6≤z.val at outside
      rcases outside with before|after
      · exact Or.inl before
      · exact Or.inr ((Nat.add_le_add_left cueRoom _).trans after)
    have h5:direct z x y=restDirect z x y:=
      texActualR6FirstResetOutsideMaterial W resetPut resetLoB resetHiB resetLowA next restDirect z x y o5
    have h6:restDirect z x y=rest z x y:=
      texActualR6Cue79ReturnOutsideMaterial W hk local79 (44:Fin 79) (78:Fin 79) firstOrderEntry rest z x y o6
    have hOrder0:rest z x y=fallback z x y:=by
      unfold rest texActualR6FirstOrderPrefixSuffixMaterial
      rw [dite_eq_right (fun h=>Nat.not_le_of_gt (ahead 8 (by decide)) h.1)]
    have h8:fallback z x y=fitShift z x y:=
      texActualR6AllLanePhysicalRestOutsideMaterial W np8 room8 bank8 fitShift z x y (Or.inl (ahead 8 (by decide)))
    let bankFit:=texActualR6MovingFitBankMaterial hk hp hd hh hr hg D enc low high
    let bankShift:=texOriginalActualAllSuccessfulShiftTable hk hp hd hh hr hg D enc slotLow high parentRight hiB loB
    let later:=texActualR6RangeSuffixRowsMaterial W 12 rfl bankShift (texActualR6MovingShiftOutputMaterial 0 W rfl rfl) postRest
    have h11:fitShift z x y=later z x y:=
      texActualR6RangeSuffixOutsideMaterial W 11 rfl bankFit (texActualR6MovingFitOutputMaterial 0 W rfl rfl rfl)
        later z (Or.inl (ahead 11 (by decide))) x y
    have h12:later z x y=postRest z x y:=
      texActualR6RangeSuffixOutsideMaterial W 12 rfl bankShift (texActualR6MovingShiftOutputMaterial 0 W rfl rfl)
        postRest z (Or.inl (ahead 12 (by decide))) x y
    have h13:postRest z x y=preRest z x y:=
      texActualR6MovingPostSuffixOutsideMaterial W rfl post preRest z x y (Or.inl (ahead 13 (by decide)))
    have h9:preRest z x y=entryRest z x y:=
      texActualR6MovingPrefixSuffixBeforeNineMaterial W prep incoming entryRest z x y (ahead 9 (by decide)) (ahead 16 (by decide))
    have h17:entryRest z x y=returnRest z x y:=
      texActualR6MovingEntrySuffixOutsideMaterial W movingTable returnRest z (Or.inl (ahead 17 (by decide))) x y
    have h10:returnRest z x y=late z x y:=
      texActualR6MovingReturnSuffixOutsideMaterial W rfl rfl rfl body decision late z x y (Or.inl (ahead 10 (by decide)))
    have sameLate:lateChosen=late:=rfl
    have expected:direct z x y=row:=by
      change direct z x y=lateChosen z x y
      rw [sameLate]
      exact h5.trans (h6.trans (hOrder0.trans (h8.trans (h11.trans (h12.trans (h13.trans (h9.trans (h17.trans h10))))))))
    have phys:=texActualR6CoreDirectPhysicalExactRowMaterial W gr hd hr old full allocatorStop oldA H B entry direct suffix repaintStart movingEntry
      i loI hiI loc x y
    change core cm x y=direct z x y at phys
    have rawRow:core cm x y=row:=phys.trans expected
    have outer:=texActualR6EpochSentinelPhysicalRangeRowMaterial W gr core allocatorStop token T rootEntry home rootLow i (by omega) (by omega) loc x y
    change S (lift cm) x y=⟨lift (core cm x y).state,(core cm x y).writeA,(core cm x y).writeB,
      (core cm x y).moveA,(core cm x y).moveB⟩ at outer
    rw [rawRow] at outer
    exact outer

end TwoTapes.Physical.Preparation
