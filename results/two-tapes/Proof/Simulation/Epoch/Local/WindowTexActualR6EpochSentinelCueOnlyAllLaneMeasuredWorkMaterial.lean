module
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
theorem texActualR6EpochSentinelCueOnlyAllLaneMeasuredWorkMaterial {q a p b r k n g u v opening closing : Nat}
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
    (launch : Fin u) (workHigh : Fin (2*a)→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord (2*a) (r*TexActualR6DecoderRawBMaterial p b)) (Fin g))
    (fixed : Fin v) (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB : Int→Prop)
    (visits : ∀ t≤paid,ownsA (run bank c t).headA∧ownsB (run bank c t).headB) :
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
    let P:=texUnitSplitOriginalProgram S (lift zero) returned launch workHigh unit
    let wrap (d : Configuration (q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1)
      (2*a) (r*TexActualR6DecoderRawBMaterial p b)):=texActualNonrootPhysicalWrap (u:=u) d fixed ordinal coin cursor latch
    ∀ (prior : Nat) (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl (q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1) u v k g))
      (TexTwoTapeOriginalWord (2*a) (r*TexActualR6DecoderRawBMaterial p b)) (OriginalPaperParallelAction k (Fin g)))
      (reports : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))),
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins prior start=some (wrap seed,reports) →
    (∀ t≤prior,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
      ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)) →
    (∀ t≤paid,R t=texActualMovingRetagCfgMaterial retag (run bank c t)) ∧
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins (prior+paid) start=
      some (wrap (R paid),reports++texTwoTapeOriginalQuietReports R cursor ordinal 0 paid) ∧
    (∀ t≤prior+paid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
      ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)) :=by
  intro fallback orderRest entry suffix core lift peek zero prod live done code S rRoom mode stop retag
    seed R returned P wrap prior start reports priorWork priorFence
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
  exact texActualGuardedMeasuredRetagQuietJoinedMaterial bank S mode retag (fun _=>True) c paid (fun i _=>rows i) before
    (lift zero) returned launch workHigh unit fixed source coins ordinal coin cursor latch ownsA ownsB (fun i _=>away i) visits
    prior start reports priorWork priorFence

end TwoTapes.Physical.Preparation
