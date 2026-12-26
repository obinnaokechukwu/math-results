module
public import WindowTexActualR6EpochSentinelCueOnlyMovingReturnCoveredMaterial
public import WindowTexActualR6MovingReturnChainMaterialAndReplay
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual mounted moving return goes from the true measured body into its
measured decision on the fixed physical controller. Every paid physical prefix
is the same quiet Work prefix, including the literal accumulated clock,
attained final mode and actual physical visits. No extra seam tick. -/
theorem texActualR6EpochSentinelCueOnlyMovingReturnQuietWorkMaterialAndReplay {q p a b K k g r opening closing u v n8 : Nat}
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
    (c : Configuration (texOriginalActualMovingFullReturnCount K k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (bodyPaid decisionPaid : Nat)
    (bodyEarly : ∀ t<bodyPaid,(run returnBody c t).state≠texOriginalActualMovingFullReturnPositiveStop K k ∧
      (run returnBody c t).state≠texOriginalActualMovingFullReturnNegativeStop K k)
    (bodyHit : (run returnBody c bodyPaid).state=texOriginalActualMovingFullReturnPositiveStop K k ∨
      (run returnBody c bodyPaid).state=texOriginalActualMovingFullReturnNegativeStop K k)
    (ownsA ownsB : Int → Prop)
    (bodyVisits : ∀ t≤bodyPaid,ownsA (run returnBody c t).headA ∧ ownsB (run returnBody c t).headB)
    (decisionEarly : let x:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 (phaseSpliceView (0:Fin 2) (run returnBody c bodyPaid)))
      ∀ t<decisionPaid,(run returnDecision x t).state≠texOriginalActualMovingOrdinaryStop ∧
        (run returnDecision x t).state≠texOriginalActualMovingLastStop)
    (decisionHit : let x:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 (phaseSpliceView (0:Fin 2) (run returnBody c bodyPaid)))
      (run returnDecision x decisionPaid).state=texOriginalActualMovingOrdinaryStop ∨
      (run returnDecision x decisionPaid).state=texOriginalActualMovingLastStop)
    (decisionVisits : let x:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 (phaseSpliceView (0:Fin 2) (run returnBody c bodyPaid)))
      ∀ t≤decisionPaid,ownsA (run returnDecision x t).headA ∧ ownsB (run returnDecision x t).headB)
    (launch : Fin u) (workHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (Fin g))
    (fixed : Fin v) (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins : CoinTable) (ordinal coin cursor : Nat)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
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
    let bodyRoom:=texActualR6MovingReturnBodyRoomMaterial W returnWidth
    let bodyExit:=texActualR6MovingReturnExitMaterial q W returnWidth
    let bodyOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 10 0 bodyRoom bodyExit i)
    let seed:=texActualMovingRetagCfgMaterial bodyOut c
    let count:=texOriginalActualMovingFullReturnCount K k
    let decisionRoom:=texActualR6MovingReturnDecisionRoomMaterial W returnWidth
    let decisionExit:=texActualR6MovingReturnDecisionExitMaterial q W fitWidth postWidth
    let decisionOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 10 count decisionRoom decisionExit i)
    let decisionLocal:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 (phaseSpliceView (0:Fin 2) (run returnBody c bodyPaid)))
    let finish:=texActualMovingRetagCfgMaterial decisionOut (run returnDecision decisionLocal decisionPaid)
    let paid:=bodyPaid+decisionPaid
    let returned:=texActualR6ReturnedModeMaterial q W
    let P:=texUnitSplitOriginalProgram S (lift zero) (lift returned) launch workHigh unit
    let wrap (x : Configuration (q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1)
        (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)):=
        texActualNonrootPhysicalWrap (u:=u) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    (∀ t≤paid,Work t (wrap seed)=some (wrap (run S seed t),texTwoTapeOriginalQuietReports (run S seed) cursor ordinal 0 t)) ∧
    run S seed paid=finish ∧
    (∀ t≤paid,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB) ∧
    (finish.state=lift (texActualR6MovingFitModeMaterial q W fitWidth ⟨0,by unfold texActualDetectorAllFitCount; omega⟩) ∨
      finish.state=lift (texActualR6MovingLastEntryMaterial q W postWidth)) ∧
    (∀ t≤bodyPaid,run S seed t=texActualMovingRetagCfgMaterial bodyOut (run returnBody c t)) ∧
    (∀ t≤decisionPaid,run S seed (bodyPaid+t)=texActualMovingRetagCfgMaterial decisionOut (run returnDecision decisionLocal t)) := by
  intro entry returnRest entryRest preRest postRest fitShift fallback orderRest suffix movingEntry core lift peek zero prod live done code S
    bodyRoom bodyExit bodyOut seed count decisionRoom decisionExit decisionOut decisionLocal finish paid returned P wrap Work
  have phys:=texActualR6EpochSentinelCueOnlyMovingReturnCoveredMaterial W fitWidth shiftWidth postWidth ingressWidth returnWidth
    np8 room8 bank8 hOrder order hk hp hd hh hr hg D E low high slotLow parentRight highB lowB old full allocatorStop oldA H B C post prep incoming movingTable
    returnBody returnDecision direct rest repaintStart token T rootEntry home rootLow
  have chain:=texActualR6MovingReturnChainMaterialAndReplay W returnWidth fitWidth postWidth returnBody returnDecision rest lift S (lift zero)
    phys.1 phys.2 c bodyPaid decisionPaid bodyEarly bodyHit ownsA ownsB bodyVisits decisionEarly decisionHit decisionVisits
  have actual:=texActualFixedOldQuietPhysicalPrefixMaterial S (lift zero) (lift returned) launch workHigh unit fixed seed
    source coins ordinal coin cursor paid latch chain.2.1
  exact ⟨actual,chain.1,chain.2.2.1,chain.2.2.2.1,chain.2.2.2.2.1,chain.2.2.2.2.2⟩

end TwoTapes.Physical.Preparation
