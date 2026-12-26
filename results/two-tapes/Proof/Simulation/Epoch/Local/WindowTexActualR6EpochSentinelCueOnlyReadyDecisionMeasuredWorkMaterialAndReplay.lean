module
public import WindowTexActualR6EpochSentinelCueOnlyReadyMeasuredWorkFromReceiptMaterial
public import WindowTexActualR6EpochSentinelCueOnlyDecisionMeasuredWorkFromReceiptMaterial
public import WindowTexActualQuietPhysicalWorkConcatMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual same fixed-table ready28 and decision20 chronology.
The decision local seed is the physical view of the measured ready
endpoint, and both mounts use the exact same selected row factory.
No later outcome or independent configuration is assumed. -/
theorem texActualR6EpochSentinelCueOnlyReadyDecisionMeasuredWorkMaterialAndReplay {q p a b k g r opening closing u v n8 : Nat}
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
    (x : Configuration (q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1)
      (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (readyPaid decisionPaid : Nat) (ownsA ownsB : Int→Prop) (last : Bool)
    (measured : TexOriginalMeasuredWriteBank prep.ready (phaseSpliceView (0:Fin 28) x) readyPaid
      (run prep.ready (phaseSpliceView (0:Fin 28) x) readyPaid) ownsA ownsB)
    (stop : (run prep.ready (phaseSpliceView (0:Fin 28) x) readyPaid).state=27)
    (early : ∀ t<decisionPaid,(run prep.decision
      (phaseSpliceView (0:Fin 20) (run prep.ready (phaseSpliceView (0:Fin 28) x) readyPaid)) t).state≠(15:Fin 20) ∧
      (run prep.decision (phaseSpliceView (0:Fin 20) (run prep.ready (phaseSpliceView (0:Fin 28) x) readyPaid)) t).state≠(19:Fin 20))
    (decisionStop : (run prep.decision
      (phaseSpliceView (0:Fin 20) (run prep.ready (phaseSpliceView (0:Fin 28) x) readyPaid)) decisionPaid).state=if last then (19:Fin 20) else 15)
    (decisionVisits : ∀ t≤decisionPaid,ownsA (run prep.decision
      (phaseSpliceView (0:Fin 20) (run prep.ready (phaseSpliceView (0:Fin 28) x) readyPaid)) t).headA∧
      ownsB (run prep.decision (phaseSpliceView (0:Fin 20) (run prep.ready (phaseSpliceView (0:Fin 28) x) readyPaid)) t).headB)
    (launch : Fin u) (workHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (Fin g))
    (fixed : Fin v) (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins : CoinTable) (ordinal coin cursor : Nat)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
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
    let readyBank:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W prep incoming (0:Fin 4)
    let readyOutput:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W readyBank.range readyBank.off readyBank.room readyBank.exit i)
    let decisionBank:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W prep incoming (1:Fin 4)
    let decisionOutput:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W decisionBank.range decisionBank.off decisionBank.room decisionBank.exit i)
    let localSeed:=phaseSpliceView (0:Fin 28) x
    let y:=run prep.ready localSeed readyPaid
    let z:=run S x readyPaid
    let decisionSeed:=phaseSpliceView (0:Fin 20) y
    let endLocal:=run prep.decision decisionSeed decisionPaid
    let paid:=readyPaid+decisionPaid
    let returned:=texActualR6ReturnedModeMaterial q W
    let P:=texUnitSplitOriginalProgram S (lift zero) (lift returned) launch workHigh unit
    let wrap (x : Configuration (q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1)
        (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)):=
        texActualNonrootPhysicalWrap (u:=u) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    x.state=lift (texActualR6MovingFirstReadyModeMaterial q W) →
    z=texActualMovingRetagCfgMaterial readyOutput y ∧
    (run S x paid)=texActualMovingRetagCfgMaterial decisionOutput endLocal ∧
    (run S x paid).state=lift (if last then texActualR6MovingIncomingModeMaterial q W else texActualR6MovingSaverModeMaterial q W) ∧
    (∀ t≤paid,Work t (wrap x)=some (wrap (run S x t),texTwoTapeOriginalQuietReports (run S x) cursor ordinal 0 t)) ∧
    (∀ t≤paid,ownsA (run S x t).headA∧ownsB (run S x t).headB) ∧
    (∀t≤readyPaid,run S x t=texActualMovingRetagCfgMaterial readyOutput (run prep.ready localSeed t)) ∧
    (∀t≤decisionPaid,run S z t=texActualMovingRetagCfgMaterial decisionOutput (run prep.decision decisionSeed t)) :=by
  intro entry preRest postRest fitShift fallback orderRest suffix core lift peek zero prod live done code S
    readyBank readyOutput decisionBank decisionOutput localSeed y z decisionSeed endLocal paid returned P wrap Work mode
  have readyWork:=texActualR6EpochSentinelCueOnlyReadyMeasuredWorkFromReceiptMaterial W fitWidth shiftWidth postWidth ingressWidth
    hk hp hd hh hr hg D E low high slotLow parentRight highB lowB old full allocatorStop oldA H B C post prep incoming direct rest
    np8 room8 bank8 hOrder order repaintStart movingEntry token T rootEntry home rootLow x readyPaid ownsA ownsB measured stop
    launch workHigh unit fixed source coins ordinal coin cursor latch mode
  have actualZ : z=texActualMovingRetagCfgMaterial readyOutput y:=readyWork.1 readyPaid le_rfl
  have seedEq : phaseSpliceView (0:Fin 20) z=decisionSeed:=congrArg (phaseSpliceView (0:Fin 20)) actualZ
  have actualEarly : ∀ t<decisionPaid,(run prep.decision (phaseSpliceView (0:Fin 20) z) t).state≠(15:Fin 20) ∧
      (run prep.decision (phaseSpliceView (0:Fin 20) z) t).state≠(19:Fin 20):=by rw [seedEq]; exact early
  have actualStop : (run prep.decision (phaseSpliceView (0:Fin 20) z) decisionPaid).state=if last then (19:Fin 20) else 15:=by
    rw [seedEq]; exact decisionStop
  have actualVisits : ∀ t≤decisionPaid,ownsA (run prep.decision (phaseSpliceView (0:Fin 20) z) t).headA∧
      ownsB (run prep.decision (phaseSpliceView (0:Fin 20) z) t).headB:=by rw [seedEq]; exact decisionVisits
  have decisionWork:=texActualR6EpochSentinelCueOnlyDecisionMeasuredWorkFromReceiptMaterial W fitWidth shiftWidth postWidth ingressWidth
    hk hp hd hh hr hg D E low high slotLow parentRight highB lowB old full allocatorStop oldA H B C post prep incoming direct rest
    np8 room8 bank8 hOrder order repaintStart movingEntry token T rootEntry home rootLow z decisionPaid ownsA ownsB last actualEarly actualStop actualVisits
    launch workHigh unit fixed source coins ordinal coin cursor latch readyWork.2.1
  have joined := texActualQuietPhysicalWorkConcatEveryPrefixMaterial S x (originalPaperPreDriver P) source coins wrap cursor ordinal
    readyPaid decisionPaid readyWork.2.2.1 decisionWork.2.2.1
  have finalRun:run S x paid=run S z decisionPaid:=texActualPhysicalRunAddMaterial S x readyPaid decisionPaid
  have endEq : run S z decisionPaid=texActualMovingRetagCfgMaterial decisionOutput endLocal:=by
    let mode:Fin 20→Fin (q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1):=decisionOutput
    have eq:run S z decisionPaid=texActualMovingRetagCfgMaterial mode
      (run prep.decision (phaseSpliceView (0:Fin 20) z) decisionPaid):=decisionWork.1 decisionPaid le_rfl
    have mapped:=congrArg (fun w:Configuration 20 (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>
        texActualMovingRetagCfgMaterial mode (run prep.decision w decisionPaid)) seedEq
    exact eq.trans mapped
  refine ⟨actualZ,finalRun.trans endEq,?_,joined,?_,readyWork.1,?_⟩
  · rw [finalRun]; exact decisionWork.2.1
  · intro t ht
    by_cases before:t≤readyPaid
    · exact readyWork.2.2.2 t before
    · have addEq:readyPaid+(t-readyPaid)=t:=Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_not_ge before))
      have dFit:t-readyPaid≤decisionPaid:=by dsimp only [paid] at ht; omega
      rw [←addEq,texActualPhysicalRunAddMaterial S x readyPaid (t-readyPaid)]
      exact decisionWork.2.2.2 (t-readyPaid) dFit
  · intro t ht
    let mode:Fin 20→Fin (q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1):=decisionOutput
    have eq:run S z t=texActualMovingRetagCfgMaterial mode
      (run prep.decision (phaseSpliceView (0:Fin 20) z) t):=decisionWork.1 t ht
    have mapped:=congrArg (fun w:Configuration 20 (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>texActualMovingRetagCfgMaterial mode (run prep.decision w t)) seedEq
    exact eq.trans mapped

end TwoTapes.Physical.Preparation
