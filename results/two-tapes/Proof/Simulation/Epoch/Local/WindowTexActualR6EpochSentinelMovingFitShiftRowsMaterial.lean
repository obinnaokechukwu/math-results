module
public import WindowTexActualR6CoreMovingFitShiftExactRowsMaterial
public import WindowTexActualR6EpochSentinelFirstIngressRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A physical nonstartup range is unaffected by outer root dispatch and
producer-aware sentinel. The mode and every physical instruction retain
their actual finite embedding. -/
theorem texActualR6EpochSentinelPhysicalRangeRowMaterial {q a p b r opening closing : Nat}
    (W : TexActualR6CoreWidthsMaterial) (gr : 0<r)
    (core : Table (q+texActualR6CoreExtraMaterial W) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (allocatorStop : Fin W.startupModes)
    (token : Fin (r*TexActualR6DecoderRawBMaterial p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) (r*TexActualR6DecoderRawBMaterial p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W)) (home low : Fin a→Bool)
    (i : Fin 23) (physical : i.val<18) (nonstartup : i≠0)
    (idx : Fin (texActualR6CoreRangeWidthMaterial W i.val))
    (x : Fin (2*a)) (y : Fin (r*TexActualR6DecoderRawBMaterial p b)) :
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    let cm:=texActualR6CoreModeMaterial q W i idx
    let row:=core cm x y
    S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro lift peek zero prod live done code S cm row
  let E:=texActualEpochGlobalExtraMaterial opening closing
  have apart (j : Fin (texActualR6CoreRangeWidthMaterial W 0)) :
      cm≠texActualR6CoreModeMaterial q W 0 j :=
    texActualR6CoreModesDisjointMaterial q W i 0 nonstartup idx j
  have notPeek : cm≠peek :=
    (texActualR6CorePhysicalBankOutsideDispatchMaterial q W i physical idx).2.2.1
  have notProducer : phaseSpliceOldMode E cm≠prod := by
    intro eq
    have v:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+E)=>z.val) eq
    have h:cm=texActualR6CoreModeMaterial q W 0 (texActualR6StartupSentinelProducerLocalMaterial W allocatorStop) :=Fin.ext v
    exact apart _ h
  have notLive : phaseSpliceOldMode E cm≠live := by
    intro eq
    have v:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+E)=>z.val) eq
    have h:cm=texActualR6CoreModeMaterial q W 0 (texActualR6StartupSentinelHomeLocalMaterial W 0) :=Fin.ext v
    exact apart _ h
  exact texActualEpochSentinelOldRowMaterial core code token T peek rootEntry zero prod live done home low
    cm x y (Or.inl notPeek) notProducer notLive

/-- Both real detector and real successful-shift banks sit in one
actual sentinel/core table, with exact state retags and preserved
physical instructions. These are finite row statements, not a
claim that the remaining post-write banks have been executed. -/
theorem texActualR6EpochSentinelMovingFitShiftRowsMaterial {q p a b k g r opening closing : Nat}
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
    let suffix:=texActualR6FirstIngressSuffixMaterial W ingressWidth C fitShift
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
  intro entry fitShift suffix core lift modeF outputF modeS outputS peek zero prod live done code S
  have liftInj:=texActualEpochSentinelOldModeInjectiveMaterial (q:=q+texActualR6CoreExtraMaterial W) opening closing
  have rows:=texActualR6CoreMovingFitShiftExactRowsMaterial W fitWidth shiftWidth postWidth ingressWidth
    hk hp hd hh hr hg D E low high slotLow parentRight highB lowB old full allocatorStop oldA H B C direct rest repaintStart movingEntry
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
