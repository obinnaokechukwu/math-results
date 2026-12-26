module
public import WindowTexActualR6EpochSentinelCueOnlyMovingPrefixQuietWorkMaterial
public import WindowTexActualR6MovingDecisionDescriptorModesMaterial
public import WindowTexActualR6CueOnlyAllLaneRetagModeAndPoseMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual reached decision20 mounted on the exact same selected
cue-only fixed S. Genuine measured both-terminal firstness and
the actual producing 15/19 tags, no assumed next child or
physical configuration. -/
theorem texActualR6EpochSentinelCueOnlyDecisionMeasuredWorkFromReceiptMaterial {q p a b k g r opening closing u v n8 : Nat}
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
    (paid : Nat) (ownsA ownsB : Int→Prop) (last : Bool)
    (early : ∀ t<paid,(run prep.decision (phaseSpliceView (0:Fin 20) x) t).state≠(15:Fin 20)∧
      (run prep.decision (phaseSpliceView (0:Fin 20) x) t).state≠(19:Fin 20))
    (stop : (run prep.decision (phaseSpliceView (0:Fin 20) x) paid).state=if last then (19:Fin 20) else 15)
    (visits : ∀ t≤paid,ownsA (run prep.decision (phaseSpliceView (0:Fin 20) x) t).headA∧
      ownsB (run prep.decision (phaseSpliceView (0:Fin 20) x) t).headB)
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
    let bank:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W prep incoming (1:Fin 4)
    let output:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W bank.range bank.off bank.room bank.exit i)
    let localSeed:=phaseSpliceView (0:Fin 20) x
    let returned:=texActualR6ReturnedModeMaterial q W
    let P:=texUnitSplitOriginalProgram S (lift zero) (lift returned) launch workHigh unit
    let wrap (x : Configuration (q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1)
        (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)):=
        texActualNonrootPhysicalWrap (u:=u) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    x.state=lift (texActualR6MovingCurrentDecisionModeMaterial q W) →
    (∀ t≤paid,run S x t=texActualMovingRetagCfgMaterial output (run prep.decision localSeed t)) ∧
    (run S x paid).state=lift (if last then texActualR6MovingIncomingModeMaterial q W else texActualR6MovingSaverModeMaterial q W) ∧
    (∀ t≤paid,Work t (wrap x)=some (wrap (run S x t),texTwoTapeOriginalQuietReports (run S x) cursor ordinal 0 t)) ∧
    (∀ t≤paid,ownsA (run S x t).headA∧ownsB (run S x t).headB) :=by
  intro entry preRest postRest fitShift fallback orderRest suffix core lift peek zero prod live done code S bank output localSeed returned P wrap Work mode
  have mf:=texActualR6MovingDecisionDescriptorModesMaterial (q:=q) W prep incoming localSeed rfl paid last early stop
  have startMode:output localSeed.state=x.state:=(congrArg lift mf.1).trans mode.symm
  have seedEq:texActualMovingRetagCfgMaterial output localSeed=x:=
    texActualRetagCfgOfFieldsMaterial output localSeed x startMode rfl rfl rfl rfl
  have localEarly : ∀ t<paid,bank.exit (run bank.bank localSeed t).state=none:=mf.2.2
  have physics:=texActualR6EpochSentinelCueOnlyMovingPrefixPaidMaterial W fitWidth shiftWidth postWidth ingressWidth
    hk hp hd hh hr hg D E low high slotLow parentRight highB lowB old full allocatorStop oldA H B C post prep incoming direct rest
    np8 room8 bank8 hOrder order repaintStart movingEntry token T rootEntry home rootLow 1 localSeed paid localEarly
  have quiet:=texActualR6EpochSentinelCueOnlyMovingPrefixQuietWorkMaterial W fitWidth shiftWidth postWidth ingressWidth
    hk hp hd hh hr hg D E low high slotLow parentRight highB lowB old full allocatorStop oldA H B C post prep incoming direct rest
    np8 room8 bank8 hOrder order repaintStart movingEntry token T rootEntry home rootLow 1 localSeed paid localEarly
    launch workHigh unit fixed source coins ordinal coin cursor latch
  have replay : ∀ t≤paid,run S x t=texActualMovingRetagCfgMaterial output (run prep.decision localSeed t):=by
    intro t ht
    have h:=physics.1 t ht
    change run S (texActualMovingRetagCfgMaterial output localSeed) t=texActualMovingRetagCfgMaterial output (run prep.decision localSeed t) at h
    rw [seedEq] at h
    exact h
  have endMode : (run S x paid).state=lift (if last then texActualR6MovingIncomingModeMaterial q W else texActualR6MovingSaverModeMaterial q W):=by
    rw [replay paid le_rfl]
    exact congrArg lift mf.2.1
  refine ⟨replay,endMode,?_,?_⟩
  · intro t ht
    have h:=quiet.1 t ht
    change Work t (wrap (texActualMovingRetagCfgMaterial output localSeed))=some
      (wrap (texActualMovingRetagCfgMaterial output (run prep.decision localSeed t)),
        texTwoTapeOriginalQuietReports (run S (texActualMovingRetagCfgMaterial output localSeed)) cursor ordinal 0 t) at h
    rw [seedEq,←replay t ht] at h
    exact h
  · intro t ht
    rw [replay t ht]
    exact visits t ht

end TwoTapes.Physical.Preparation
