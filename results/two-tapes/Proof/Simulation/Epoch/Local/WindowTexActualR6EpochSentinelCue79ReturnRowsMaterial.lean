module
public import WindowTexActualR6Cue79ReturnDirectMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualR6StartupSentinelAddressesMaterial
public import WindowTexActualR6EpochSentinelCallerMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One actual row of the R6 first-return bank, after nesting the literal
code1 reset overlay. Startup and dispatcher override modes are disjoint.
The physical row and producing successor are computed, not assumed. -/
theorem texActualR6CoreCue79ReturnExactRowMaterial {q a p b r : Nat}
    (W : TexActualR6CoreWidthsMaterial) (hLane : 0<W.lanes) (gr : 0<r)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old : Table q a (r*TexActualR6DecoderRawBMaterial p b))
    (full : Table W.startupModes a (r*TexActualR6DecoderRawBMaterial p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 a (r*TexActualR6DecoderRawBMaterial p b))
    (H : Table 3 a (r*TexActualR6DecoderRawBMaterial p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) a (r*TexActualR6DecoderRawBMaterial p b))
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (put : Fin a→Bool→Bool→Fin a) (loB hiB : Fin (r*TexActualR6DecoderRawBMaterial p b)→Bool)
    (lowA : Fin a→Bool) (localBank : Table 79 a (r*TexActualR6DecoderRawBMaterial p b))
    (zeroStop positiveStop : Fin 79) (next : Fin (q+texActualR6CoreExtraMaterial W))
    (rest suffix : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin (r*TexActualR6DecoderRawBMaterial p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) a (r*TexActualR6DecoderRawBMaterial p b))
    (movingEntry : Fin W.movingCopy)
    (i : Fin 79) (x : Fin a) (y : Fin (r*TexActualR6DecoderRawBMaterial p b)) :
    let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
    let returnDirect:=texActualR6Cue79ReturnDirectMaterial W hLane localBank zeroStop positiveStop next rest
    let direct:=texActualR6FirstResetDirectMaterial W put loB hiB lowA (texActualR6Cue79ReturnEmbedIndexMaterial W hLane 0) returnDirect
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry
      direct suffix repaintStart movingEntry
    let row:=localBank i x y
    core (texActualR6Cue79ReturnModeMaterial q W hLane i) x y=
      ⟨texActualR6Cue79ReturnOutputMaterial q W hLane zeroStop positiveStop next row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro repaintStart returnDirect direct core row
  let loc:=texActualR6Cue79ReturnEmbedIndexMaterial W hLane i
  let off:=texActualR6CoreOffsetMaterial W 6
  let z : Fin (texActualR6CoreExtraMaterial W):=⟨off+i.val,by
    have room:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 6 23 (by decide)
    change off+(70+11*W.lanes)≤texActualR6CoreExtraMaterial W at room
    have bound:=i.isLt
    omega⟩
  have same : texActualR6CoreModeMaterial q W 6 loc=phaseSpliceNewMode q z := by
    apply Fin.ext
    rw [texActualR6CoreModeValMaterial]
    change q+off+i.val=q+(off+i.val)
    omega
  have physical:=texActualR6CoreDispatchedPhysicalRowMaterial W gr hd hr old full allocatorStop oldA H B
    ingressEntry direct suffix repaintStart movingEntry 6 (by decide) loc x y
  change core (texActualR6Cue79ReturnModeMaterial q W hLane i) x y=
    texActualR6CoreBodyMaterial W old full allocatorStop oldA H B ingressEntry direct suffix
      (texActualR6CoreModeMaterial q W 6 loc) x y at physical
  rw [physical,same]
  let nextMode:=texActualR6CoreModeMaterial q W 14 ingressEntry
  let D:=texActualR6StartupBankMaterial W full allocatorStop oldA H B nextMode
  let fallback (v : Fin (texActualR6CoreExtraMaterial W)) (xa : Fin a) (yb : Fin (r*TexActualR6DecoderRawBMaterial p b)):=
    if v.val<texActualR6CoreOffsetMaterial W 8 then direct v xa yb else suffix v xa yb
  change texActualStaticContinuationMaterial old (texActualEpochStaticBankListFutureMaterial [D] fallback)
    (phaseSpliceNewMode q z) x y=_
  rw [texActualStaticContinuationNewRowMaterial]
  change texActualEpochStaticBankFutureMaterial D fallback z x y=_
  have startRoom:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 1 6 (by decide)
  change texActualR6CoreOffsetMaterial W 1+texActualR6CoreRangeWidthMaterial W 1≤off at startRoom
  rw [(texActualR6CoreDirectOffsetEquationsMaterial W).1] at startRoom
  have outside : ¬(D.offset≤z.val ∧ z.val<D.offset+D.size) := by
    change ¬(0≤texActualR6CoreOffsetMaterial W 6+i.val ∧
      texActualR6CoreOffsetMaterial W 6+i.val<0+texActualR6CoreRangeWidthMaterial W 0)
    omega
  unfold texActualEpochStaticBankFutureMaterial
  rw [dite_eq_right outside]
  have directRoom:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 6 8 (by decide)
  change off+(70+11*W.lanes)≤texActualR6CoreOffsetMaterial W 8 at directRoom
  have yesDirect : z.val<texActualR6CoreOffsetMaterial W 8 := by
    have lt:=i.isLt
    change off+i.val<texActualR6CoreOffsetMaterial W 8
    omega
  unfold fallback
  rw [ite_eq_left yesDirect]
  have priorRoom:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 5 6 (by decide)
  change texActualR6CoreOffsetMaterial W 5+(3+(W.slotFactor+11)+3)≤off at priorRoom
  have resetOutside : texActualR6CoreOffsetMaterial W 5+((3+(W.slotFactor+1))+7)≤z.val := by
    change texActualR6CoreOffsetMaterial W 5+((3+(W.slotFactor+1))+7)≤off+i.val
    omega
  have prior : direct z x y=returnDirect z x y :=
    texActualR6FirstResetOutsideMaterial W put loB hiB lowA (texActualR6Cue79ReturnEmbedIndexMaterial W hLane 0)
      returnDirect z x y (Or.inr resetOutside)
  rw [prior]
  exact texActualR6Cue79ReturnDirectExactRowMaterial W hLane localBank zeroStop positiveStop next rest i x y

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual range6 return rows survive the literal same R6 core,
outer epoch dispatcher and producer-aware sentinel. No row
or future physical configuration is postulated. -/
theorem texActualR6EpochSentinelCue79ReturnRowsMaterial {q a p b r opening closing : Nat}
    (W : TexActualR6CoreWidthsMaterial) (hLane : 0<W.lanes) (gr : 0<r)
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
    (lowA : Fin (2*a)→Bool) (localBank : Table 79 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (zeroStop positiveStop : Fin 79) (next : Fin (q+texActualR6CoreExtraMaterial W))
    (nextApart : ∀ i,texActualR6Cue79ReturnModeMaterial q W hLane i≠next)
    (rest suffix : Fin (texActualR6CoreExtraMaterial W)→Fin (2*a)→Fin (r*TexActualR6DecoderRawBMaterial p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (movingEntry : Fin W.movingCopy)
    (token : Fin (r*TexActualR6DecoderRawBMaterial p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) (r*TexActualR6DecoderRawBMaterial p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (home low : Fin a→Bool) :
    let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
    let returnDirect:=texActualR6Cue79ReturnDirectMaterial W hLane localBank zeroStop positiveStop next rest
    let direct:=texActualR6FirstResetDirectMaterial W put loB hiB lowA (texActualR6Cue79ReturnEmbedIndexMaterial W hLane 0) returnDirect
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry
      direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let mode:=fun i=>lift (texActualR6Cue79ReturnModeMaterial q W hLane i)
    let output:=fun i=>lift (texActualR6Cue79ReturnOutputMaterial q W hLane zeroStop positiveStop next i)
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    (∀ i,mode i≠lift zero) ∧
    (∀ i,mode i≠lift next) ∧
    (∀ i,i=zeroStop ∨ i=positiveStop → output i=lift next) ∧
    (∀ i,i≠zeroStop → i≠positiveStop → output i=mode i) ∧
    (∀ i x y,let row:=localBank i x y
      S (mode i) x y=⟨output row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) := by
  intro repaintStart returnDirect direct core lift mode output peek zero prod live done code S
  let E:=texActualEpochGlobalExtraMaterial opening closing
  let loc:=texActualR6Cue79ReturnEmbedIndexMaterial W hLane
  let cm (i : Fin 79):=texActualR6CoreModeMaterial q W 6 (loc i)
  have liftInj:=@texActualEpochSentinelOldModeInjectiveMaterial (q+texActualR6CoreExtraMaterial W) opening closing
  have apart (i : Fin 79)
      (j : Fin (texActualR6CoreRangeWidthMaterial W 0)) : cm i≠texActualR6CoreModeMaterial q W 0 j :=
    texActualR6CoreModesDisjointMaterial q W 6 0 (by decide) (loc i) j
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i eq
    have h:cm i=zero :=liftInj eq
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 6 (by decide) (loc i)).2.2.2.2 h
  · intro i eq
    have h:cm i=next :=liftInj eq
    exact nextApart i h
  · intro i hit
    unfold output texActualR6Cue79ReturnOutputMaterial
    rw [ite_eq_left hit]
  · intro i awayZ awayP
    unfold output texActualR6Cue79ReturnOutputMaterial
    rw [ite_eq_right (fun h=>h.elim awayZ awayP)]
  · intro i x y row
    have notPeek : cm i≠peek :=
      (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 6 (by decide) (loc i)).2.2.1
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
    have native:=texActualR6CoreCue79ReturnExactRowMaterial W hLane gr hd hr old full allocatorStop oldA H B
      ingressEntry put loB hiB lowA localBank zeroStop positiveStop next rest suffix movingEntry i x y
    have coreRow : core (cm i) x y=
      ⟨texActualR6Cue79ReturnOutputMaterial q W hLane zeroStop positiveStop next row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ :=native
    change S (mode i) x y=⟨lift (core (cm i) x y).state,(core (cm i) x y).writeA,
      (core (cm i) x y).writeB,(core (cm i) x y).moveA,(core (cm i) x y).moveB⟩ at outer
    rw [coreRow] at outer
    exact outer

end TwoTapes.Physical.Preparation
