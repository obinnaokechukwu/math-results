module
public import WindowTexActualR6CoreFirstResetExactRowMaterial
public import WindowTexActualR6StartupSentinelAddressesMaterial
public import WindowTexActualR6EpochSentinelCallerMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual range5 reset rows survive the literal same R6 core,
outer epoch dispatcher and producer-aware sentinel. No row
or future physical configuration is postulated. -/
theorem texActualR6EpochSentinelFirstResetRowsMaterial {q a p b r opening closing : Nat}
    (W : TexActualR6CoreWidthsMaterial) (gr : 0<r)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old : Table q (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (full : Table W.startupModes (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (H : Table 3 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (put : Fin (2*a)→Bool→Bool→Fin (2*a))
    (loB hiB : Fin (r*TexActualR6DecoderRawBMaterial p b)→Bool)
    (lowA : Fin (2*a)→Bool) (next : Fin (texActualR6CoreRangeWidthMaterial W 6))
    (rest suffix : Fin (texActualR6CoreExtraMaterial W)→Fin (2*a)→Fin (r*TexActualR6DecoderRawBMaterial p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (movingEntry : Fin W.movingCopy)
    (token : Fin (r*TexActualR6DecoderRawBMaterial p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) (r*TexActualR6DecoderRawBMaterial p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (home low : Fin a→Bool) :
    let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
    let direct:=texActualR6FirstResetDirectMaterial W put loB hiB lowA next rest
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry
      direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let mode:=fun i=>lift (texActualR6FirstResetModeMaterial q W i)
    let output:=fun i=>lift (texActualR6FirstResetOutputMaterial q W next i)
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    (∀ i,mode i≠lift zero) ∧
    (∀ i,mode i≠lift (texActualR6CoreModeMaterial q W 6 next)) ∧
    output (texActualR6FirstResetStopMaterial W)=lift (texActualR6CoreModeMaterial q W 6 next) ∧
    (∀ i,i≠texActualR6FirstResetStopMaterial W → output i=mode i) ∧
    (∀ i x y,let row:=texActualFirstReturnResetBankMaterial W.slotFactor put loB hiB lowA i x y
      S (mode i) x y=⟨output row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) := by
  intro repaintStart direct core lift mode output peek zero prod live done code S
  let E:=texActualEpochGlobalExtraMaterial opening closing
  let loc:=texActualR6FirstResetEmbedIndexMaterial W
  let cm (i : Fin ((3+(W.slotFactor+1))+7)):=texActualR6CoreModeMaterial q W 5 (loc i)
  have liftInj:=@texActualEpochSentinelOldModeInjectiveMaterial (q+texActualR6CoreExtraMaterial W) opening closing
  have apart (i : Fin ((3+(W.slotFactor+1))+7))
      (j : Fin (texActualR6CoreRangeWidthMaterial W 0)) : cm i≠texActualR6CoreModeMaterial q W 0 j :=
    texActualR6CoreModesDisjointMaterial q W 5 0 (by decide) (loc i) j
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i eq
    have h:cm i=zero :=liftInj eq
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 5 (by decide) (loc i)).2.2.2.2 h
  · intro i eq
    have h:cm i=texActualR6CoreModeMaterial q W 6 next :=liftInj eq
    exact texActualR6CoreModesDisjointMaterial q W 5 6 (by decide) (loc i) next h
  · unfold output texActualR6FirstResetOutputMaterial
    rw [ite_eq_left rfl]
  · intro i away
    unfold output texActualR6FirstResetOutputMaterial
    rw [ite_eq_right away]
  · intro i x y row
    have notPeek : cm i≠peek :=
      (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 5 (by decide) (loc i)).2.2.1
    have notProducer : phaseSpliceOldMode E (cm i)≠prod := by
      intro eq
      have v:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+E)=>z.val) eq
      have h:cm i=texActualR6CoreModeMaterial q W 0 (texActualR6StartupSentinelProducerLocalMaterial W allocatorStop) :=Fin.ext v
      exact apart i _ h
    have notLive : phaseSpliceOldMode E (cm i)≠live := by
      intro eq
      have v:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+E)=>z.val) eq
      have h:cm i=texActualR6CoreModeMaterial q W 0 (texActualR6StartupSentinelHomeLocalMaterial W 0) :=Fin.ext v
      exact apart i _ h
    have outer:=texActualEpochSentinelOldRowMaterial core code token T peek rootEntry zero prod live done home low
      (cm i) x y (Or.inl notPeek) notProducer notLive
    have native:=texActualR6CoreFirstResetExactRowMaterial W gr hd hr old full allocatorStop oldA H B
      ingressEntry put loB hiB lowA next rest suffix movingEntry i x y
    have coreRow : core (cm i) x y=
      ⟨texActualR6FirstResetOutputMaterial q W next row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ :=native
    change S (mode i) x y=⟨lift (core (cm i) x y).state,(core (cm i) x y).writeA,
      (core (cm i) x y).writeB,(core (cm i) x y).moveA,(core (cm i) x y).moveB⟩ at outer
    rw [coreRow] at outer
    exact outer

end TwoTapes.Physical.Preparation
