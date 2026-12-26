module
public import WindowTexActualR6MovingPrefixThroughLaterSuffixMaterial
public import WindowTexActualR6MovingPostRangeThroughFitIngressMaterial
public import WindowTexActualR6MovingPostFlagRowsMaterial
public import WindowTexActualR6EpochSentinelMovingFitShiftRowsMaterial
public import WindowTexActualR6CueOnlyRangeEightOutsideLaterMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every actual range13 post physical row survives the same full
outer sentinel/caller/core and both earlier overlapping bank checks.
The raw post suffix row is lifted exactly; no terminal/writes/motion
change beyond its existing literal selected retag. -/
theorem texActualR6EpochSentinelCueOnlyMovingPostCoveredMaterial {q p a b k g r opening closing n8 : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (ingressWidth : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k)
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
    (direct rest : Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (token : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (home rootLow : Fin (TexSelectedAllocatorFullA p a)→Bool) :
    let entry:=texActualR6FirstIngressEntryMaterial W ingressWidth
    let postRest:=texActualR6MovingPostSuffixMaterial W postWidth post rest
    let fitShift:=texActualR6MovingFitShiftSuffixMaterial W fitWidth shiftWidth postWidth hk hp hd hh hr hg D E
      low high slotLow parentRight highB lowB postRest
    let fallback:=texActualR6AllLanePhysicalRestMaterial W np8 room8 bank8 fitShift
    let orderRest:=texActualR6FirstOrderPrefixSuffixMaterial W hOrder order fallback
    let suffix:=texActualR6FirstIngressSuffixMaterial W ingressWidth C orderRest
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
    (∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 13),lift (texActualR6CoreModeMaterial q W 13 loc)≠lift zero) ∧
    (∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 13)) x y,
      let cm:=texActualR6CoreModeMaterial q W 13 loc
      let z:=texActualR6RangeExtraIndexMaterial W 13 loc
      let row:=postRest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) := by
  intro entry postRest fitShift fallback orderRest suffix core lift peek zero prod live done code S
  have liftInj:=texActualEpochSentinelOldModeInjectiveMaterial (q:=q+texActualR6CoreExtraMaterial W) opening closing
  have nonzero (loc : Fin (texActualR6CoreRangeWidthMaterial W 13)) :
      lift (texActualR6CoreModeMaterial q W 13 loc)≠lift zero := by
    intro eq
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 13 (by decide) loc).2.2.2.2 (liftInj eq)
  have covered (loc : Fin (texActualR6CoreRangeWidthMaterial W 13))
      (x : Fin (TexActualSuccessShiftA p a)) (y : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
      let cm:=texActualR6CoreModeMaterial q W 13 loc
      let z:=texActualR6RangeExtraIndexMaterial W 13 loc
      let row:=postRest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    intro cm z row
    have physical:=texActualR6CoreSuffixPhysicalExactRowMaterial W (texEpochRecordGuidePos hg) hd hr old full allocatorStop oldA H B
      entry direct suffix repaintStart movingEntry 13 (by decide) (by decide) loc x y
    change core cm x y=suffix z x y at physical
    have disjoint:=texActualR6MovingPostRangeThroughFitIngressMaterial W fitWidth shiftWidth postWidth ingressWidth
      hk hp hd hh hr hg D E low high slotLow parentRight highB lowB C postRest loc x y
    have out14:=texActualR6RangeExtraOutsideOtherMaterial W 13 14 (by decide) loc
    have bridge:suffix z x y=texActualR6FirstIngressSuffixMaterial W ingressWidth C fitShift z x y:=by
      change texActualR6FirstIngressSuffixMaterial W ingressWidth C orderRest z x y=_
      rw [texActualR6FirstIngressSuffixOutsideMaterial W ingressWidth C orderRest z out14 x y,
        texActualR6FirstIngressSuffixOutsideMaterial W ingressWidth C fitShift z out14 x y]
      exact texActualR6CueOnlyRangeEightOutsideLaterMaterial W np8 room8 bank8 hOrder order fitShift 13 (by decide) loc x y
    have raw : core cm x y=row := physical.trans (bridge.trans disjoint)
    have outer:=texActualR6EpochSentinelPhysicalRangeRowMaterial W (texEpochRecordGuidePos hg) core allocatorStop token T rootEntry home rootLow
      13 (by decide) (by decide) loc x y
    change S (lift cm) x y=⟨lift (core cm x y).state,(core cm x y).writeA,(core cm x y).writeB,
      (core cm x y).moveA,(core cm x y).moveB⟩ at outer
    rw [raw] at outer
    exact outer
  exact ⟨nonzero,covered⟩

end TwoTapes.Physical.Preparation
