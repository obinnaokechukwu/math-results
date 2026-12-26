module
public import WindowTexActualR6CoreCueOnlyMovingFitShiftExactRowsMaterial
public import WindowTexActualR6EpochSentinelMovingFitShiftRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualR6EpochSentinelCueOnlyMovingFitShiftRowsMaterial {q p a b k g r opening closing n8 : Nat}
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
    (direct rest : Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (token : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (home rootLow : Fin (TexSelectedAllocatorFullA p a)→Bool) :
    let entry:=texActualR6FirstIngressEntryMaterial W ingressWidth
    let fitShift:=texActualR6MovingFitShiftSuffixMaterial W fitWidth shiftWidth postWidth hk hp hd hh hr hg D E
      low high slotLow parentRight highB lowB rest
    let fallback:=texActualR6AllLanePhysicalRestMaterial W np8 room8 bank8 fitShift
    let orderRest:=texActualR6FirstOrderPrefixSuffixMaterial W hOrder order fallback
    let suffix:=texActualR6FirstIngressSuffixMaterial W ingressWidth C orderRest
    let core:=texActualR6CoreDispatchedRowsMaterial W (texEpochRecordGuidePos hg) hd hr old full allocatorStop oldA H B
      entry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let modeF:=fun i=>lift (texActualR6MovingFitModeMaterial q W fitWidth i)
    let outputF:=fun i=>lift (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth i)
    let modeS:=fun i=>lift (texActualR6MovingShiftModeMaterial q W shiftWidth i)
    let outputS:=fun i=>lift (texActualR6MovingShiftOutputMaterial q W shiftWidth postWidth i)
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize r) (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (texEpochRecordGuidePos hg)
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home rootLow
    (∀ i,modeF i≠lift zero) ∧
    (∀ i,modeS i≠lift zero) ∧
    (∀ i x y,let row:=texActualR6MovingFitBankMaterial hk hp hd hh hr hg D E low high i x y
      S (modeF i) x y=⟨outputF row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) ∧
    (∀ i x y,let row:=texOriginalActualAllSuccessfulShiftTable hk hp hd hh hr hg D E slotLow high parentRight highB lowB i x y
      S (modeS i) x y=⟨outputS row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) := by
  intro entry fitShift fallback orderRest suffix core lift modeF outputF modeS outputS peek zero prod live done code S
  have liftInj:=texActualEpochSentinelOldModeInjectiveMaterial (q:=q+texActualR6CoreExtraMaterial W) opening closing
  have rows:=texActualR6CoreCueOnlyMovingFitShiftExactRowsMaterial W fitWidth shiftWidth postWidth ingressWidth
    np8 room8 bank8 hOrder order hk hp hd hh hr hg D E low high slotLow parentRight highB lowB old full allocatorStop oldA H B C direct rest repaintStart movingEntry
  refine ⟨?_,?_,?_,?_⟩
  · intro i eq
    have cm:texActualR6MovingFitModeMaterial q W fitWidth i=zero :=liftInj eq
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 11 (by decide) (Fin.cast fitWidth.symm i)).2.2.2.2 cm
  · intro i eq
    have cm:texActualR6MovingShiftModeMaterial q W shiftWidth i=zero :=liftInj eq
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 12 (by decide) (Fin.cast shiftWidth.symm i)).2.2.2.2 cm
  · intro i x y row
    let cm:=texActualR6MovingFitModeMaterial q W fitWidth i
    have outer:=texActualR6EpochSentinelPhysicalRangeRowMaterial W (texEpochRecordGuidePos hg) core allocatorStop token T rootEntry home rootLow
      11 (by decide) (by decide) (Fin.cast fitWidth.symm i) x y
    change S (modeF i) x y=⟨lift (core cm x y).state,(core cm x y).writeA,(core cm x y).writeB,
      (core cm x y).moveA,(core cm x y).moveB⟩ at outer
    have native : core cm x y=⟨texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth row.state,
      row.writeA,row.writeB,row.moveA,row.moveB⟩ :=rows.1 i x y
    rw [native] at outer
    exact outer
  · intro i x y row
    let cm:=texActualR6MovingShiftModeMaterial q W shiftWidth i
    have outer:=texActualR6EpochSentinelPhysicalRangeRowMaterial W (texEpochRecordGuidePos hg) core allocatorStop token T rootEntry home rootLow
      12 (by decide) (by decide) (Fin.cast shiftWidth.symm i) x y
    change S (modeS i) x y=⟨lift (core cm x y).state,(core cm x y).writeA,(core cm x y).writeB,
      (core cm x y).moveA,(core cm x y).moveB⟩ at outer
    have native : core cm x y=⟨texActualR6MovingShiftOutputMaterial q W shiftWidth postWidth row.state,
      row.writeA,row.writeB,row.moveA,row.moveB⟩ :=rows.2 i x y
    rw [native] at outer
    exact outer

end TwoTapes.Physical.Preparation
