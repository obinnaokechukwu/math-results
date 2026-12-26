module
public import WindowTexActualR6CoreFirstIngressExactRowMaterial
public import WindowTexActualR6StartupSentinelAddressesMaterial
public import WindowTexActualR6EpochSentinelCallerMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every genuine range-14 ingress row survives the *same* R6
physical core, epoch root dispatcher and producer-aware sentinel.
The local state alphabet is the literal four-bank factory. Its
producing row is retagged into the true prepared/zero singleton,
without a stationary launch tick, while every physical write and
motion is retained. The other ranges of the P factory are still
explicit finite inputs, not asserted executions. -/
theorem texActualR6EpochSentinelFirstIngressRowsMaterial {q a p b r k opening closing : Nat}
    (W : TexActualR6CoreWidthsMaterial) (gr : 0<r)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old : Table q (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (full : Table W.startupModes (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (H : Table 3 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (width : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k)
    (C : TexActualR6FirstDirectFixedBanksMaterial k (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (direct rest : Fin (texActualR6CoreExtraMaterial W)→Fin (2*a)→Fin (r*TexActualR6DecoderRawBMaterial p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (token : Fin (r*TexActualR6DecoderRawBMaterial p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) (r*TexActualR6DecoderRawBMaterial p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (home low : Fin a→Bool) :
    let _E:=texActualEpochGlobalExtraMaterial opening closing
    let entry:=texActualR6FirstIngressEntryMaterial W width
    let suffix:=texActualR6FirstIngressSuffixMaterial W width C rest
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B entry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let mode:=fun i=>lift (texActualR6FirstIngressLocalModeMaterial q W width i)
    let output:=fun i=>lift (texActualR6FirstIngressOutputModeMaterial q W width i)
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prepared:=texActualR6PreparedModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    (∀ i,mode i≠lift zero) ∧
    Function.Injective mode ∧
    output (texActualR6FirstDirectPositiveTerminalMaterial k)=lift prepared ∧
    output (texActualR6FirstDirectZeroTerminalMaterial k)=lift zero ∧
    (∀ i,i≠texActualR6FirstDirectPositiveTerminalMaterial k → i≠texActualR6FirstDirectZeroTerminalMaterial k → output i=mode i) ∧
    (∀ i x y,let row:=texActualR6FirstDirectFixedIngressTableMaterial C i x y
      S (mode i) x y=⟨output row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) := by
  intro _E entry suffix core lift mode output peek zero prepared prod live done code S
  let loc (i : Fin (texActualR6FirstDirectIngressModeCountMaterial k)) : Fin (texActualR6CoreRangeWidthMaterial W 14):=
    Fin.cast width.symm i
  let cm (i : Fin (texActualR6FirstDirectIngressModeCountMaterial k)):=texActualR6CoreModeMaterial q W 14 (loc i)
  have liftInj:=@texActualEpochSentinelOldModeInjectiveMaterial (q+texActualR6CoreExtraMaterial W) opening closing
  have apart (i : Fin (texActualR6FirstDirectIngressModeCountMaterial k))
      (j : Fin (texActualR6CoreRangeWidthMaterial W 0)) :
      cm i≠texActualR6CoreModeMaterial q W 0 j :=
    texActualR6CoreModesDisjointMaterial q W 14 0 (by decide) (loc i) j
  have modes:=texActualR6FirstIngressOutputModesMaterial q W width
  refine ⟨?_,?_,congrArg lift modes.1,congrArg lift modes.2.1,?_,?_⟩
  · intro i eq
    have h:cm i=zero :=liftInj eq
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 14 (by decide) (loc i)).2.2.2.2 h
  · intro i j eq
    have h:cm i=cm j :=liftInj eq
    have hv:loc i=loc j :=texActualR6CoreModeInjectiveMaterial q W 14 h
    have value:=congrArg (fun z : Fin (texActualR6CoreRangeWidthMaterial W 14)=>z.val) hv
    exact Fin.ext value
  · intro i np nz
    exact congrArg lift (modes.2.2 i np nz)
  · intro i x y row
    have notPeek : cm i≠peek :=
      (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 14 (by decide) (loc i)).2.2.1
    have notProducer : phaseSpliceOldMode _E (cm i)≠prod := by
      intro eq
      have v:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+_E)=>z.val) eq
      have h:cm i=texActualR6CoreModeMaterial q W 0 (texActualR6StartupSentinelProducerLocalMaterial W allocatorStop) :=Fin.ext v
      exact apart i _ h
    have notLive : phaseSpliceOldMode _E (cm i)≠live := by
      intro eq
      have v:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+_E)=>z.val) eq
      have h:cm i=texActualR6CoreModeMaterial q W 0 (texActualR6StartupSentinelHomeLocalMaterial W 0) :=Fin.ext v
      exact apart i _ h
    have outer:=texActualEpochSentinelOldRowMaterial core code token T peek rootEntry zero prod live done home low
      (cm i) x y (Or.inl notPeek) notProducer notLive
    have native:=texActualR6CoreFirstIngressExactRowMaterial W gr hd hr old full allocatorStop oldA H B
      width C direct rest repaintStart movingEntry i x y
    have coreRow : core (cm i) x y=
      ⟨texActualR6FirstIngressOutputModeMaterial q W width row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ :=native
    change S (mode i) x y=⟨lift (core (cm i) x y).state,(core (cm i) x y).writeA,
      (core (cm i) x y).writeB,(core (cm i) x y).moveA,(core (cm i) x y).moveB⟩ at outer
    rw [coreRow] at outer
    exact outer

end TwoTapes.Physical.Preparation
