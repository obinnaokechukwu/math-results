module
public import WindowTexActualR6MovingPostRangeThroughFitIngressMaterial
public import WindowTexActualR6MovingPrefixThroughLaterSuffixMaterial
public import WindowTexActualR6AllLanePhysicalRestMaterial
public import WindowTexActualR6FirstOrderPrefixMaterial
public import WindowTexActualR6MovingPrefixExactRowsMaterial
public import WindowTexActualR6MovingPostFlagRowsMaterial
public import WindowTexActualR6EpochSentinelMovingFitShiftRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact actual moving range9/16 coverage on the distinct cue-only
fixed S: the genuine selected all-lane range8 fallback and ordinary
first comparator prefix have disjoint rows. Existing actual moving
fit/shift/post and preparation/incoming prefix rows therefore retain
their exact literal producing successors in this same S. No assumed
whole table identity or new physical run. -/
theorem texActualR6EpochSentinelCueOnlyMovingPrefixCoveredMaterial {q p a b k g r opening closing n8 : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (ingressWidth : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k)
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
    (direct rest : Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (np8 : 0<n8) (room8 : n8≤W.epochAllLaneModes)
    (bank8 : Table n8 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (hOrder : 13≤W.epochAllLaneModes)
    (order : Table 13 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (token : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (home rootLow : Fin (TexSelectedAllocatorFullA p a)→Bool)
    (i:Fin 23) (range:i=(9:Fin 23)∨i=(16:Fin 23)) :
    let entry:=texActualR6FirstIngressEntryMaterial W ingressWidth
    let preRest:=texActualR6MovingPrefixSuffixMaterial W prep incoming rest
    let postRest:=texActualR6MovingPostSuffixMaterial W postWidth post preRest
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
    (∀ loc:Fin (texActualR6CoreRangeWidthMaterial W i.val),lift (texActualR6CoreModeMaterial q W i loc)≠lift zero) ∧
    (∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W i.val)) x y,
      let cm:=texActualR6CoreModeMaterial q W i loc
      let z:=texActualR6RangeExtraIndexMaterial W i loc
      let row:=preRest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) := by
  intro entry preRest postRest fitShift fallback orderRest suffix core lift peek zero prod live done code S
  have physical:i.val<18:=by rcases range with rfl|rfl <;> decide
  have after:8≤i.val:=by rcases range with rfl|rfl <;> decide
  have notStartup:i≠0:=by rcases range with rfl|rfl <;> decide
  have liftInj:=texActualEpochSentinelOldModeInjectiveMaterial (q:=q+texActualR6CoreExtraMaterial W) opening closing
  have nonzero (loc:Fin (texActualR6CoreRangeWidthMaterial W i.val)) :
      lift (texActualR6CoreModeMaterial q W i loc)≠lift zero := by
    intro eq
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W i physical loc).2.2.2.2 (liftInj eq)
  have covered (loc:Fin (texActualR6CoreRangeWidthMaterial W i.val))
      (x:Fin (TexActualSuccessShiftA p a)) (y:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
      let cm:=texActualR6CoreModeMaterial q W i loc
      let z:=texActualR6RangeExtraIndexMaterial W i loc
      let row:=preRest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    intro cm z row
    have phys:=texActualR6CoreSuffixPhysicalExactRowMaterial W (texEpochRecordGuidePos hg) hd hr old full allocatorStop oldA H B
      entry direct suffix repaintStart movingEntry i after physical loc x y
    change core cm x y=suffix z x y at phys
    have separated:=texActualR6MovingPrefixThroughLaterSuffixMaterial W fitWidth shiftWidth postWidth ingressWidth
      hk hp hd hh hr hg D E low high slotLow parentRight highB lowB C post preRest i range loc x y
    have other14 : i.val≠14:=by rcases range with rfl|rfl <;> decide
    have away14:=texActualR6RangeExtraOutsideOtherMaterial W i 14 other14 loc
    have firstOutside:=texActualR6FirstIngressSuffixOutsideMaterial W ingressWidth C orderRest z away14 x y
    have firstOldOutside:=texActualR6FirstIngressSuffixOutsideMaterial W ingressWidth C fitShift z away14 x y
    have after8 : 8<i.val:=by rcases range with rfl|rfl <;> decide
    have sep8:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 8 i.val after8
    change texActualR6CoreOffsetMaterial W 8+W.epochAllLaneModes≤texActualR6CoreOffsetMaterial W i.val at sep8
    have zv : z.val=texActualR6CoreOffsetMaterial W i.val+loc.val:=rfl
    have above : texActualR6CoreOffsetMaterial W 8+W.epochAllLaneModes≤z.val:=by
      rw [zv]
      exact sep8.trans (Nat.le_add_right _ _)
    have aboveOrder : texActualR6CoreOffsetMaterial W 8+13≤z.val:=
      (Nat.add_le_add_left hOrder _).trans above
    have aboveBank : texActualR6CoreOffsetMaterial W 8+n8≤z.val:=
      (Nat.add_le_add_left room8 _).trans above
    have orderOutside : orderRest z x y=fallback z x y:=by
      unfold orderRest texActualR6FirstOrderPrefixSuffixMaterial
      rw [dite_eq_right (fun h=>Nat.not_lt_of_ge aboveOrder h.2)]
    have bankOutside : fallback z x y=fitShift z x y:=
      texActualR6AllLanePhysicalRestOutsideMaterial W np8 room8 bank8 fitShift z x y (Or.inr aboveBank)
    have raw:core cm x y=row:=
      phys.trans (firstOutside.trans (orderOutside.trans (bankOutside.trans (firstOldOutside.symm.trans separated))))
    have outer:=texActualR6EpochSentinelPhysicalRangeRowMaterial W (texEpochRecordGuidePos hg) core allocatorStop token T rootEntry home rootLow
      i physical notStartup loc x y
    change S (lift cm) x y=⟨lift (core cm x y).state,(core cm x y).writeA,(core cm x y).writeB,
      (core cm x y).moveA,(core cm x y).moveB⟩ at outer
    rw [raw] at outer
    exact outer
  exact ⟨nonzero,covered⟩

end TwoTapes.Physical.Preparation
