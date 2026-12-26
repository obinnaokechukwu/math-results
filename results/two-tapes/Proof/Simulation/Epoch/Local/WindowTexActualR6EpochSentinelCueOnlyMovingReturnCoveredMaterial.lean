module
public import WindowTexActualR6MovingPostRangeThroughFitIngressMaterial
public import WindowTexActualR6MovingPrefixThroughLaterSuffixMaterial
public import WindowTexActualR6MovingReturnPrefixOutsideMaterial
public import WindowTexActualR6MovingReturnSuffixMaterial
public import WindowTexActualR6MovingEntrySuffixMaterial
public import WindowTexActualR6MovingPostFlagRowsMaterial
public import WindowTexActualR6EpochSentinelMovingFitShiftRowsMaterial
public import WindowTexActualR6CueOnlyRangeEightOutsideLaterMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every actual range10 physical entry row survives the same full
outer sentinel/caller/core and both earlier overlapping bank checks.
The raw prefix suffix row is lifted exactly; no terminal/writes/motion
change beyond its existing literal selected retag. -/
theorem texActualR6EpochSentinelCueOnlyMovingReturnCoveredMaterial {q p a b K k g r opening closing n8 : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (ingressWidth : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k)
    (returnWidth : W.movingCopy=texOriginalActualMovingFullReturnCount K k+20)
    (np8:0<n8) (room8:n8≤W.epochAllLaneModes)
    (bank8:Table n8 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (hOrder:13≤W.epochAllLaneModes) (order:Table 13 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (hk : 0<k) (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high slotLow : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (old : Table q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (full : Table W.startupModes (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (H : Table 3 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (C : TexActualR6FirstDirectFixedBanksMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (post : TexActualR6MovingPostBanksMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (prep:TexActualR6MovingPreparationBanksMaterial W.lanes (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (incoming:Table (texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1+1)) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (movingTable:Table 26 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (returnBody : Table (texOriginalActualMovingFullReturnCount K k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (returnDecision : Table 20 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (direct rest : Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3))
    (token : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (home rootLow : Fin (TexSelectedAllocatorFullA p a)→Bool)
    :
    let entry:=texActualR6FirstIngressEntryMaterial W ingressWidth
    let returnRest:=texActualR6MovingReturnSuffixMaterial W returnWidth fitWidth postWidth returnBody returnDecision rest
    let entryRest:=texActualR6MovingEntrySuffixMaterial W movingTable returnRest
    let preRest:=texActualR6MovingPrefixSuffixMaterial W prep incoming entryRest
    let postRest:=texActualR6MovingPostSuffixMaterial W postWidth post preRest
    let fitShift:=texActualR6MovingFitShiftSuffixMaterial W fitWidth shiftWidth postWidth hk hp hd hh hr hg D E
      low high slotLow parentRight highB lowB postRest
    let fallback:=texActualR6AllLanePhysicalRestMaterial W np8 room8 bank8 fitShift
    let orderRest:=texActualR6FirstOrderPrefixSuffixMaterial W hOrder order fallback
    let suffix:=texActualR6FirstIngressSuffixMaterial W ingressWidth C orderRest
    let movingEntry : Fin W.movingCopy:=⟨0,by rw [returnWidth]; omega⟩
    let core:=texActualR6CoreDispatchedRowsMaterial W (texEpochRecordGuidePos hg) hd hr old full allocatorStop oldA H B
      entry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize r) (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (texEpochRecordGuidePos hg)
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home rootLow
    (∀ loc:Fin W.movingCopy,lift (texActualR6CoreModeMaterial q W 10 loc)≠lift zero) ∧
    (∀ (loc:Fin W.movingCopy) x y,
      let cm:=texActualR6CoreModeMaterial q W 10 loc
      let z:=texActualR6RangeExtraIndexMaterial W 10 loc
      let row:=returnRest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) := by
  intro entry returnRest entryRest preRest postRest fitShift fallback orderRest suffix movingEntry core lift peek zero prod live done code S
  have liftInj:=texActualEpochSentinelOldModeInjectiveMaterial (q:=q+texActualR6CoreExtraMaterial W) opening closing
  have nonzero (loc:Fin W.movingCopy):
      lift (texActualR6CoreModeMaterial q W 10 loc)≠lift zero := by
    intro eq
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 10 (by decide) loc).2.2.2.2 (liftInj eq)
  have covered (loc:Fin W.movingCopy)
      (x:Fin (TexActualSuccessShiftA p a)) (y:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
      let cm:=texActualR6CoreModeMaterial q W 10 loc
      let z:=texActualR6RangeExtraIndexMaterial W 10 loc
      let row:=returnRest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    intro cm z row
    let idx:Fin (texActualR6CoreRangeWidthMaterial W 10):=loc
    have phys:=texActualR6CoreSuffixPhysicalExactRowMaterial W (texEpochRecordGuidePos hg) hd hr old full allocatorStop oldA H B
      entry direct suffix repaintStart movingEntry 10 (by decide) (by decide) idx x y
    change core cm x y=suffix z x y at phys
    have out14:=texActualR6RangeExtraOutsideOtherMaterial W 10 14 (by decide) idx
    have out11:=texActualR6RangeExtraOutsideOtherMaterial W 10 11 (by decide) idx
    have out12:=texActualR6RangeExtraOutsideOtherMaterial W 10 12 (by decide) idx
    have out13:=texActualR6RangeExtraOutsideOtherMaterial W 10 13 (by decide) idx
    have separated:suffix z x y=preRest z x y:=by
      change texActualR6FirstIngressSuffixMaterial W ingressWidth C orderRest z x y=preRest z x y
      rw [texActualR6FirstIngressSuffixOutsideMaterial W ingressWidth C orderRest z out14 x y]
      have sep8:=texActualR6CueOnlyRangeEightOutsideLaterMaterial W np8 room8 bank8 hOrder order fitShift 10 (by decide) idx x y
      change orderRest z x y=fitShift z x y at sep8
      rw [sep8]
      unfold fitShift texActualR6MovingFitShiftSuffixMaterial
      rw [texActualR6RangeSuffixOutsideMaterial W 11 fitWidth _ _ _ z out11 x y]
      rw [texActualR6RangeSuffixOutsideMaterial W 12 shiftWidth _ _ _ z out12 x y]
      exact texActualR6MovingPostSuffixOutsideMaterial W postWidth post preRest z x y out13
    have prefixEq:preRest z x y=entryRest z x y:=
      texActualR6MovingReturnPrefixOutsideMaterial W prep incoming entryRest loc x y
    have out17:=texActualR6RangeExtraOutsideOtherMaterial W 10 17 (by decide) idx
    have entryEq : entryRest z x y=returnRest z x y :=
      texActualR6MovingEntrySuffixOutsideMaterial W movingTable returnRest z out17 x y
    have raw:=phys.trans (separated.trans (prefixEq.trans entryEq))
    have outer:=texActualR6EpochSentinelPhysicalRangeRowMaterial W (texEpochRecordGuidePos hg) core allocatorStop token T rootEntry home rootLow
      10 (by decide) (by decide) idx x y
    change S (lift cm) x y=⟨lift (core cm x y).state,(core cm x y).writeA,(core cm x y).writeB,
      (core cm x y).moveA,(core cm x y).moveB⟩ at outer
    rw [raw] at outer
    exact outer
  exact ⟨nonzero,covered⟩

end TwoTapes.Physical.Preparation
