module
public import WindowTexActualR6CoreFirstOrderExactRowMaterial
public import WindowTexActualR6StartupSentinelAddressesMaterial
public import WindowTexActualR6EpochSentinelCallerMaterial
public import WindowTexActualR6CoreRange8SuffixRowMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualR6FirstOrderOverlayFallbackEqualityMaterial
public import WindowTexActualR6AllLanePhysicalRestMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual literal first-lane comparator range8 row survives same
core, ingress overlay, outer epoch and producer-aware sentinel.
Only true nonterminal local indices are claimed; the real final
sign-specific suffix stays with the actual fixed rest. -/
theorem texActualR6EpochSentinelFirstOrderRowsMaterial {q a p b r k opening closing : Nat}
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
    (hWidth : 13≤W.epochAllLaneModes)
    (L : Table 13 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (direct rest : Fin (texActualR6CoreExtraMaterial W)→Fin (2*a)→Fin (r*TexActualR6DecoderRawBMaterial p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (token : Fin (r*TexActualR6DecoderRawBMaterial p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) (r*TexActualR6DecoderRawBMaterial p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (home low : Fin a→Bool) :
    let _E:=texActualEpochGlobalExtraMaterial opening closing
    let entry:=texActualR6FirstIngressEntryMaterial W width
    let orderRest:=texActualR6FirstOrderPrefixSuffixMaterial W hWidth L rest
    let suffix:=texActualR6FirstIngressSuffixMaterial W width C orderRest
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B entry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let mode:=fun i=>lift (texActualR6FirstOrderModeMaterial q W hWidth i)
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    (∀ i,mode i≠lift zero) ∧
    Function.Injective mode ∧
    (∀ i,i≠8 → i≠10 → i≠12 → ∀ x y,let row:=L i x y
      S (mode i) x y=⟨mode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) := by
  intro _E entry orderRest suffix core lift mode peek zero prod live done code S
  let loc:=texActualR6FirstOrderEmbedIndexMaterial W hWidth
  let cm (i : Fin 13):=texActualR6CoreModeMaterial q W 8 (loc i)
  have liftInj:=@texActualEpochSentinelOldModeInjectiveMaterial (q+texActualR6CoreExtraMaterial W) opening closing
  have apart (i : Fin 13)
      (j : Fin (texActualR6CoreRangeWidthMaterial W 0)) :
      cm i≠texActualR6CoreModeMaterial q W 0 j :=
    texActualR6CoreModesDisjointMaterial q W 8 0 (by decide) (loc i) j
  refine ⟨?_,?_,?_⟩
  · intro i eq
    have h:cm i=zero :=liftInj eq
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 8 (by decide) (loc i)).2.2.2.2 h
  · intro i j eq
    have h:cm i=cm j :=liftInj eq
    have hv:loc i=loc j :=texActualR6CoreModeInjectiveMaterial q W 8 h
    have value:=congrArg (fun z : Fin (texActualR6CoreRangeWidthMaterial W 8)=>z.val) hv
    exact Fin.ext value
  · intro i h8 h10 h12 x y row
    have notPeek : cm i≠peek :=
      (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 8 (by decide) (loc i)).2.2.1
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
    have native:=texActualR6CoreFirstOrderExactRowMaterial W gr hd hr old full allocatorStop oldA H B
      width C hWidth L direct rest repaintStart movingEntry i h8 h10 h12 x y
    have coreRow : core (cm i) x y=
      ⟨texActualR6FirstOrderModeMaterial q W hWidth row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ :=native
    change S (mode i) x y=⟨lift (core (cm i) x y).state,(core (cm i) x y).writeA,
      (core (cm i) x y).writeB,(core (cm i) x y).moveA,(core (cm i) x y).moveB⟩ at outer
    rw [coreRow] at outer
    exact outer

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The literal full fixed epoch/sentinel rows on range8
are the actual chosen continuation rows retagged to the
same epoch, outside all caller/sentinel overrides. -/
theorem texActualR6EpochSentinelRange8SuffixRowMaterial {q a p b r k opening closing : Nat}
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
    let mode:=fun loc : Fin (texActualR6CoreRangeWidthMaterial W 8)=>lift (texActualR6CoreModeMaterial q W 8 loc)
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    (∀ loc,mode loc≠lift zero) ∧
    (∀ loc x y,
      let z : Fin (texActualR6CoreExtraMaterial W):=⟨texActualR6CoreOffsetMaterial W 8+loc.val,by
        have room:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 8 23 (by decide)
        change texActualR6CoreOffsetMaterial W 8+W.epochAllLaneModes≤texActualR6CoreExtraMaterial W at room
        have cap : loc.val<W.epochAllLaneModes := loc.isLt
        omega⟩
      let row:=rest z x y
      S (mode loc) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) := by
  intro _E entry suffix core lift mode peek zero prod live done code S
  let cm (loc : Fin (texActualR6CoreRangeWidthMaterial W 8)):=texActualR6CoreModeMaterial q W 8 loc
  have liftInj:=@texActualEpochSentinelOldModeInjectiveMaterial (q+texActualR6CoreExtraMaterial W) opening closing
  have apart (loc : Fin (texActualR6CoreRangeWidthMaterial W 8))
      (j : Fin (texActualR6CoreRangeWidthMaterial W 0)) : cm loc≠texActualR6CoreModeMaterial q W 0 j :=
    texActualR6CoreModesDisjointMaterial q W 8 0 (by decide) loc j
  refine ⟨?_,?_⟩
  · intro loc eq
    have h:cm loc=zero :=liftInj eq
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 8 (by decide) loc).2.2.2.2 h
  · intro loc x y z row
    have notPeek : cm loc≠peek :=
      (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 8 (by decide) loc).2.2.1
    have notProducer : phaseSpliceOldMode _E (cm loc)≠prod := by
      intro eq
      have v:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+_E)=>z.val) eq
      have h:cm loc=texActualR6CoreModeMaterial q W 0 (texActualR6StartupSentinelProducerLocalMaterial W allocatorStop) :=Fin.ext v
      exact apart loc _ h
    have notLive : phaseSpliceOldMode _E (cm loc)≠live := by
      intro eq
      have v:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+_E)=>z.val) eq
      have h:cm loc=texActualR6CoreModeMaterial q W 0 (texActualR6StartupSentinelHomeLocalMaterial W 0) :=Fin.ext v
      exact apart loc _ h
    have outer:=texActualEpochSentinelOldRowMaterial core code token T peek rootEntry zero prod live done home low
      (cm loc) x y (Or.inl notPeek) notProducer notLive
    have coreRow : core (cm loc) x y=row :=
      texActualR6CoreRange8SuffixRowMaterial W gr hd hr old full allocatorStop oldA H B width C direct rest repaintStart movingEntry loc x y
    change S (mode loc) x y=⟨lift (core (cm loc) x y).state,(core (cm loc) x y).writeA,
      (core (cm loc) x y).writeB,(core (cm loc) x y).moveA,(core (cm loc) x y).moveB⟩ at outer
    rw [coreRow] at outer
    exact outer

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- All rows on the actual distinct cue-only S complete all-lane bank,
using the one exact comparator proper-prefix equality. The actual
complete fallback itself supplies branch and later rows, with genuine
final ready-mode retag. No supplied future execution. -/
theorem texActualR6EpochSentinelCueOnlyAllLaneRowsMaterial {q a p b r k n opening closing : Nat}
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
    (hOrder : 13≤W.epochAllLaneModes)
    (order : Table 13 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (np : 0<n) (room : n≤W.epochAllLaneModes) (nRoom : 14≤n)
    (bank : Table n (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (ordinary : ∀ (i : Fin 13),i≠8→i≠10→i≠12→∀ x y,
      let embed:=fun j : Fin 13=> (⟨j.val,by have h:=j.isLt; omega⟩ : Fin n)
      let row:=order i x y
      bank (embed i) x y=⟨embed row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (direct restLater : Fin (texActualR6CoreExtraMaterial W)→Fin (2*a)→Fin (r*TexActualR6DecoderRawBMaterial p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (token : Fin (r*TexActualR6DecoderRawBMaterial p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) (r*TexActualR6DecoderRawBMaterial p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (home low : Fin a→Bool) :
    let fallback:=texActualR6AllLanePhysicalRestMaterial W np room bank restLater
    let orderRest:=texActualR6FirstOrderPrefixSuffixMaterial W hOrder order fallback
    let entry:=texActualR6FirstIngressEntryMaterial W width
    let suffix:=texActualR6FirstIngressSuffixMaterial W width C orderRest
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B entry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    let rRoom : 0+n≤texActualR6CoreRangeWidthMaterial W 8:=by
      change 0+n≤W.epochAllLaneModes
      simpa only [Nat.zero_add] using room
    let mode:=fun i : Fin n=>lift (texActualR6MovingRangeSubModeMaterial q W 8 0 rRoom i)
    let stop : Fin n:=⟨n-1,by omega⟩
    let retag:=fun i : Fin n=>lift (texActualR6MovingRangeSubRetagMaterial q W 8 0 rRoom
        (fun l=>if l=stop then some (texActualR6MovingFirstReadyModeMaterial q W) else none) i)
    (∀ i,mode i≠lift zero) ∧
    ∀ i : Fin n,∀ x y,let row:=bank i x y
      S (mode i) x y=⟨retag row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ :=by
  intro fallback orderRest entry suffix core lift peek zero prod live done code S rRoom mode stop retag
  obtain ⟨away,rows⟩:=texActualR6EpochSentinelRange8SuffixRowMaterial W gr hd hr old full allocatorStop oldA H B
    width C direct orderRest repaintStart movingEntry token T rootEntry home low
  have eq : orderRest=fallback:=texActualR6FirstOrderOverlayFallbackEqualityMaterial W np room hOrder nRoom order bank restLater ordinary
  refine ⟨fun i=>away (texActualR6MovingRangeSubLocalMaterial W 8 0 rRoom i),?_⟩
  intro i x y row
  let loc:=texActualR6MovingRangeSubLocalMaterial W 8 0 rRoom i
  let z:=texActualR6RangeExtraIndexMaterial W (8:Fin 23) loc
  have global:=rows loc x y
  change S (mode i) x y=⟨lift (orderRest z x y).state,(orderRest z x y).writeA,
    (orderRest z x y).writeB,(orderRest z x y).moveA,(orderRest z x y).moveB⟩ at global
  have literal:=texActualR6AllLanePhysicalRestRowMaterial W np room bank restLater i x y
  change fallback z x y=⟨texActualR6MovingRangeSubRetagMaterial q W 8 0 rRoom
      (fun l=>if l=stop then some (texActualR6MovingFirstReadyModeMaterial q W) else none) row.state,
      row.writeA,row.writeB,row.moveA,row.moveB⟩ at literal
  rw [eq,literal] at global
  exact global

end TwoTapes.Physical.Preparation
