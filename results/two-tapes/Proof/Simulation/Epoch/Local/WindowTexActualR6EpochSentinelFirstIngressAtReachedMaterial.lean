module
public import WindowTexActualR6EpochSentinelFirstIngressPaidMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Reached global configuration at the exact startup-to-ingress
terminal, not an independent guessed local run. Build the genuine
local mode-zero seed from *its* actual head cells and tapes. On a
locally measured first-direct prefix, every global configuration
at the original clock plus the local paid clock equals the actual
local result with only the producing-state retag. No re-launch tick,
no separate global state witness and no future local trace assumed
other than the genuinely measured local firstness to be supplied
by the actual stage/choice/branch producer. -/
theorem texActualR6EpochSentinelFirstIngressAtReachedMaterial {q a p b r k opening closing : Nat}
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
    (home low : Fin a→Bool)
    (start : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
      (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (preCut cut : Nat) (positive : 0<cut) :
    let entry:=texActualR6FirstIngressEntryMaterial W width
    let suffix:=texActualR6FirstIngressSuffixMaterial W width C rest
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B entry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let _mode:=fun i=>lift (texActualR6FirstIngressLocalModeMaterial q W width i)
    let output:=fun i=>lift (texActualR6FirstIngressOutputModeMaterial q W width i)
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prepared:=texActualR6PreparedModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    let actual:=run S start
    let reached:=actual preCut
    let c : Configuration (texActualR6FirstDirectIngressModeCountMaterial k) (2*a) (r*TexActualR6DecoderRawBMaterial p b):=
      ⟨⟨0,by unfold texActualR6FirstDirectIngressModeCountMaterial texActualR6FirstDirectStageModeCountMaterial; omega⟩,
        reached.tapeA,reached.tapeB,reached.headA,reached.headB⟩
    let R:=run (texActualR6FirstDirectFixedIngressTableMaterial C) c
    let cfg:=fun d : Configuration (texActualR6FirstDirectIngressModeCountMaterial k) (2*a) (r*TexActualR6DecoderRawBMaterial p b)=>
      (⟨output d.state,d.tapeA,d.tapeB,d.headA,d.headB⟩ :
        Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
          (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    reached.state=lift (texActualR6CoreModeMaterial q W 14 entry) →
    (∀ t<cut,(R t).state≠texActualR6FirstDirectPositiveTerminalMaterial k ∧
      (R t).state≠texActualR6FirstDirectZeroTerminalMaterial k) →
    (∀ t≤cut,actual (preCut+t)=cfg (R t)) ∧
    (∀ t<cut,(actual (preCut+t)).state≠lift zero) ∧
    ((R cut).state=texActualR6FirstDirectPositiveTerminalMaterial k→(actual (preCut+cut)).state=lift prepared) ∧
    ((R cut).state=texActualR6FirstDirectZeroTerminalMaterial k→(actual (preCut+cut)).state=lift zero) := by
  intro entry suffix core lift _mode output peek zero prepared prod live done code S actual reached c R cfg hit first
  let seed : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
    (2*a) (r*TexActualR6DecoderRawBMaterial p b):=⟨_mode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩
  have modeEq : _mode c.state=lift (texActualR6CoreModeMaterial q W 14 entry) := rfl
  have seedEq : seed=reached := by
    change (⟨_mode c.state,reached.tapeA,reached.tapeB,reached.headA,reached.headB⟩ :
      Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
        (2*a) (r*TexActualR6DecoderRawBMaterial p b))=reached
    rw [modeEq,←hit]
  have concat (t : Nat) : actual (preCut+t)=run S seed t := by
    rw [seedEq]
    induction t with
    | zero => rfl
    | succ t ih =>
      change step S (actual (preCut+t))=step S (run S reached t)
      rw [ih]
  have mounted:=texActualR6EpochSentinelFirstIngressPaidMaterial W gr hd hr old full allocatorStop oldA H B width C
    direct rest repaintStart movingEntry token T rootEntry home low c cut positive first
  obtain ⟨same,away,pos,unit⟩:=mounted
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    rw [concat]
    exact same t ht
  · intro t ht
    rw [concat]
    exact away t ht
  · intro final
    rw [concat]
    exact pos final
  · intro final
    rw [concat]
    exact unit final

end TwoTapes.Physical.Preparation
