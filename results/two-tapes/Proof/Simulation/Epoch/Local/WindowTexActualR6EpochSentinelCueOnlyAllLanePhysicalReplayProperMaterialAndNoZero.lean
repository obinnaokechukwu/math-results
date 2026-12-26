module
public import WindowTexActualGuardedMeasuredRetagPhysicalReplayMaterial
public import WindowTexActualR6EpochSentinelCueOnlyAllLaneRowsMaterial
public import WindowTexActualGuardedMeasuredRetagQuietJoinedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Mount ACTUAL whole measured all-lane local bank from genuine
first cue inlet on the distinct cue-only fixed S. Exact all
physical replay and actual quiet Work/visits are inherited from
the literal native local measured cut; only the actual final
local stop retags to existing range9 ready0. No extra tick. -/
theorem texActualR6EpochSentinelCueOnlyAllLanePhysicalReplayProperMaterialAndNoZero {q a p b r k n opening closing : Nat}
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
    (home low : Fin a→Bool)
    (c : Configuration n (2*a) (r*TexActualR6DecoderRawBMaterial p b)) (paid : Nat)
    (early : ∀ t<paid,(run bank c t).state.val≠n-1)
    :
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
    let _mode:=fun i : Fin n=>lift (texActualR6MovingRangeSubModeMaterial q W 8 0 rRoom i)
    let stop : Fin n:=⟨n-1,by omega⟩
    let retag:=fun i : Fin n=>lift (texActualR6MovingRangeSubRetagMaterial q W 8 0 rRoom
        (fun l=>if l=stop then some (texActualR6MovingFirstReadyModeMaterial q W) else none) i)
    let seed:=texActualMovingRetagCfgMaterial retag c
    let R:=run S seed
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    (∀ t≤paid,R t=texActualMovingRetagCfgMaterial retag (run bank c t) ∧ (R t).state≠returned) ∧
    (∀t<paid,(R t).state≠lift zero) :=by
  intro fallback orderRest entry suffix core lift peek zero prod live done code S rRoom mode stop retag seed R returned
  obtain ⟨away,rows⟩:=texActualR6EpochSentinelCueOnlyAllLaneRowsMaterial W gr hd hr old full allocatorStop oldA H B
    width C hOrder order np room nRoom bank ordinary direct restLater repaintStart movingEntry token T rootEntry home low
  have before (t : Nat) (ht : t<paid) : True ∧ retag (run bank c t).state=mode (run bank c t).state :=by
    refine ⟨True.intro,?_⟩
    have notStop : (run bank c t).state≠stop:=by
      intro eq
      exact early t ht (congrArg Fin.val eq)
    change lift (texActualR6MovingRangeSubRetagMaterial q W 8 0 rRoom
      (fun l=>if l=stop then some (texActualR6MovingFirstReadyModeMaterial q W) else none) (run bank c t).state)=_
    unfold texActualR6MovingRangeSubRetagMaterial
    simp only [ite_eq_right notStop]
    rfl
  have replay:=texActualGuardedMeasuredRetagPhysicalReplayMaterial bank S mode retag (fun _=>True) c paid
    (fun i _=>rows i) before
  have nonreturn:∀i,retag i≠returned:=by
    intro i bad
    have eq:=texActualEpochSentinelOldModeInjectiveMaterial opening closing bad
    change texActualR6MovingRangeSubRetagMaterial q W 8 0 rRoom
      (fun l=>if l=stop then some (texActualR6MovingFirstReadyModeMaterial q W) else none) i=texActualR6ReturnedModeMaterial q W at eq
    unfold texActualR6MovingRangeSubRetagMaterial at eq
    dsimp only at eq
    by_cases h:i=stop
    · rw [ite_eq_left h] at eq
      exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 9 (by decide) _).2.1 eq
    · rw [ite_eq_right h] at eq
      exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 8 (by decide)
        (texActualR6MovingRangeSubLocalMaterial W 8 0 rRoom i)).2.1 eq
  constructor
  · intro t ht
    have eq:R t=texActualMovingRetagCfgMaterial retag (run bank c t):=replay t ht
    refine ⟨eq,?_⟩
    rw [eq]
    exact nonreturn _
  · intro t ht
    have eq:R t=texActualMovingRetagCfgMaterial retag (run bank c t):=replay t ht.le
    rw [eq]
    change retag (run bank c t).state≠lift zero
    rw [(before t ht).2]
    exact away _

end TwoTapes.Physical.Preparation
