module
public import WindowTexActualR6EpochSentinelFirstIngressAtReachedMaterial
public import WindowTexActualR6EpochSentinelFirstIngressQuietWorkMaterial
public import WindowTexActualQuietPhysicalWorkConcatMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The real already-paid quiet prefix of a single fixed P
reaches its actual first-direct start. Its literal local mode-zero
seed is built from the real reached physical tapes/heads. The
actual locally measured producing prefix is then paid, not
hypothesized as a global Work segment. The native same-run
quiet concat pays precisely preCut+cut with real report lists.
Neither a new seed, a launch tick nor a future full I4 is assumed. -/
theorem texActualR6EpochSentinelFirstIngressAtReachedQuietWorkMaterial
    {q a p b r k opening closing u v lanes gamma : Nat}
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
    (home low : Fin a→Bool) (launch : Fin u) (high : Fin (2*a)→Bool)
    (unit : OriginalPaperPreWorkProgram 2 lanes (TexUnitMountedControl u v lanes gamma)
      (TexTwoTapeOriginalWord (2*a) (r*TexActualR6DecoderRawBMaterial p b)) (Fin gamma))
    (fixed : Fin v)
    (source : CommandSchedule (OriginalPaperParallelAction lanes (Fin gamma))) (coins : CoinTable)
    (ordinal coin cursor preCut cut : Nat) (positive : 0<cut)
    (latch : Option (LatchedInput (OriginalPaperParallelAction lanes (Fin gamma))))
    (start : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
      (2*a) (r*TexActualR6DecoderRawBMaterial p b)) :
    let entry:=texActualR6FirstIngressEntryMaterial W width
    let suffix:=texActualR6FirstIngressSuffixMaterial W width C rest
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B entry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let _mode:=fun i=>lift (texActualR6FirstIngressLocalModeMaterial q W width i)
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let returned:=texActualR6ReturnedModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    let P:=texUnitSplitOriginalProgram S (lift zero) (lift returned) launch high unit
    let actual:=run S start
    let reached:=actual preCut
    let c : Configuration (texActualR6FirstDirectIngressModeCountMaterial k) (2*a) (r*TexActualR6DecoderRawBMaterial p b):=
      ⟨⟨0,by unfold texActualR6FirstDirectIngressModeCountMaterial texActualR6FirstDirectStageModeCountMaterial; omega⟩,
        reached.tapeA,reached.tapeB,reached.headA,reached.headB⟩
    let R:=run (texActualR6FirstDirectFixedIngressTableMaterial C) c
    let wrap (x : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
      (2*a) (r*TexActualR6DecoderRawBMaterial p b)):=texActualNonrootPhysicalWrap (u:=u) x fixed ordinal coin cursor latch
    reached.state=lift (texActualR6CoreModeMaterial q W 14 entry) →
    (∀ t<cut,(R t).state≠texActualR6FirstDirectPositiveTerminalMaterial k ∧
      (R t).state≠texActualR6FirstDirectZeroTerminalMaterial k) →
    (∀ t≤preCut,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap start)=
      some (wrap (actual t),texTwoTapeOriginalQuietReports actual cursor ordinal 0 t)) →
    ∀ t≤preCut+cut,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap start)=
      some (wrap (actual t),texTwoTapeOriginalQuietReports actual cursor ordinal 0 t) := by
  intro entry suffix core lift _mode peek zero returned prod live done code S P actual reached c R wrap hit first prior
  let localStart : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
      (2*a) (r*TexActualR6DecoderRawBMaterial p b):=⟨_mode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩
  have modeEq : _mode c.state=lift (texActualR6CoreModeMaterial q W 14 entry) :=rfl
  have seedEq : localStart=reached := by
    change (⟨_mode c.state,reached.tapeA,reached.tapeB,reached.headA,reached.headB⟩ :
      Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
        (2*a) (r*TexActualR6DecoderRawBMaterial p b))=reached
    rw [modeEq,←hit]
  have localWork:=texActualR6EpochSentinelFirstIngressQuietWorkMaterial W gr hd hr old full allocatorStop oldA H B
    width C direct rest repaintStart movingEntry token T rootEntry home low launch high unit fixed source coins
    ordinal coin cursor cut latch c positive first
  have right : ∀ t≤cut,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap reached)=
      some (wrap (run S reached t),texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 t) := by
    intro t ht
    have localEq : texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap localStart)=
      some (wrap (run S localStart t),texTwoTapeOriginalQuietReports (run S localStart) cursor ordinal 0 t) :=localWork t ht
    rwa [seedEq] at localEq
  exact texActualQuietPhysicalWorkConcatEveryPrefixMaterial S start (originalPaperPreDriver P) source coins wrap
    cursor ordinal preCut cut prior right

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- A single real reached prefix of the fixed R6 program supplies the
literal four-bank stage seed, not a separate local configuration.
The previously measured local stage/choice/branch gives its two
terminal-avoidance and lease facts. The actual native global mount
then carries all local fields, the genuine terminal retag, actual
physical ownership, and the exact quiet Work on this same global
clock. These are one witness; no future child run, new paid tick,
or equality to the old unclean program is assumed. -/
theorem texActualR6EpochSentinelFirstIngressSameReachedWorkMaterial
    {q a p b r k opening closing u v lanes gamma : Nat}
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
    (home low : Fin a→Bool) (launch : Fin u) (high : Fin (2*a)→Bool)
    (unit : OriginalPaperPreWorkProgram 2 lanes (TexUnitMountedControl u v lanes gamma)
      (TexTwoTapeOriginalWord (2*a) (r*TexActualR6DecoderRawBMaterial p b)) (Fin gamma))
    (fixed : Fin v) (ownsA ownsB : Int→Prop)
    (source : CommandSchedule (OriginalPaperParallelAction lanes (Fin gamma))) (coins : CoinTable)
    (ordinal coin cursor preCut cut : Nat) (positive : 0<cut)
    (latch : Option (LatchedInput (OriginalPaperParallelAction lanes (Fin gamma))))
    (start : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
      (2*a) (r*TexActualR6DecoderRawBMaterial p b)) :
    let entry:=texActualR6FirstIngressEntryMaterial W width
    let suffix:=texActualR6FirstIngressSuffixMaterial W width C rest
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B entry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let output:=fun i=>lift (texActualR6FirstIngressOutputModeMaterial q W width i)
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prepared:=texActualR6PreparedModeMaterial q W
    let returned:=texActualR6ReturnedModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    let P:=texUnitSplitOriginalProgram S (lift zero) (lift returned) launch high unit
    let actual:=run S start
    let reached:=actual preCut
    let stageSeed : Configuration (texActualR6FirstDirectStageModeCountMaterial k) (2*a) (r*TexActualR6DecoderRawBMaterial p b):=
      ⟨⟨0,by unfold texActualR6FirstDirectStageModeCountMaterial; omega⟩,
        reached.tapeA,reached.tapeB,reached.headA,reached.headB⟩
    let c:=phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 stageSeed))
    let R:=run (texActualR6FirstDirectFixedIngressTableMaterial C) c
    let cfg:=fun d : Configuration (texActualR6FirstDirectIngressModeCountMaterial k) (2*a) (r*TexActualR6DecoderRawBMaterial p b)=>
      (⟨output d.state,d.tapeA,d.tapeB,d.headA,d.headB⟩ :
        Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
          (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    let wrap (x : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
      (2*a) (r*TexActualR6DecoderRawBMaterial p b)):=texActualNonrootPhysicalWrap (u:=u) x fixed ordinal coin cursor latch
    reached.state=lift (texActualR6CoreModeMaterial q W 14 entry) →
    (∀ t<cut,(R t).state≠texActualR6FirstDirectPositiveTerminalMaterial k ∧
      (R t).state≠texActualR6FirstDirectZeroTerminalMaterial k) →
    (∀ t≤cut,ownsA (R t).headA ∧ ownsB (R t).headB) →
    (∀ t≤preCut,ownsA (actual t).headA ∧ ownsB (actual t).headB) →
    (∀ t≤preCut,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap start)=
      some (wrap (actual t),texTwoTapeOriginalQuietReports actual cursor ordinal 0 t)) →
    (∀ t≤cut,actual (preCut+t)=cfg (R t)) ∧
    (∀ t<cut,(actual (preCut+t)).state≠lift zero) ∧
    ((R cut).state=texActualR6FirstDirectPositiveTerminalMaterial k→(actual (preCut+cut)).state=lift prepared) ∧
    ((R cut).state=texActualR6FirstDirectZeroTerminalMaterial k→(actual (preCut+cut)).state=lift zero) ∧
    (∀ t≤cut,ownsA (actual (preCut+t)).headA ∧ ownsB (actual (preCut+t)).headB) ∧
    (∀ t≤preCut+cut,ownsA (actual t).headA ∧ ownsB (actual t).headB) ∧
    (∀ t≤preCut+cut,∀ z rs,
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap start)=some (z,rs) →
      ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
    ∀ t≤preCut+cut,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap start)=
      some (wrap (actual t),texTwoTapeOriginalQuietReports actual cursor ordinal 0 t) := by
  intro entry suffix core lift output peek zero prepared returned prod live done code S P actual reached stageSeed c R cfg wrap
    hit first localVisits priorVisits prior
  have mounted:=texActualR6EpochSentinelFirstIngressAtReachedMaterial W gr hd hr old full allocatorStop oldA H B
    width C direct rest repaintStart movingEntry token T rootEntry home low start preCut cut positive hit first
  have same : ∀ t≤cut,actual (preCut+t)=cfg (R t) :=mounted.1
  have work:=texActualR6EpochSentinelFirstIngressAtReachedQuietWorkMaterial W gr hd hr old full allocatorStop oldA H B
    width C direct rest repaintStart movingEntry token T rootEntry home low launch high unit fixed source coins
    ordinal coin cursor preCut cut positive latch start hit first prior
  have suffixVisits : ∀ t≤cut,ownsA (actual (preCut+t)).headA ∧ ownsB (actual (preCut+t)).headB := by
    intro t cap
    rw [same t cap]
    exact localVisits t cap
  have allVisits : ∀ t≤preCut+cut,ownsA (actual t).headA ∧ ownsB (actual t).headB := by
    intro t cap
    by_cases early : t≤preCut
    · exact priorVisits t early
    · let j:=t-preCut
      have date : preCut+j=t := by dsimp [j]; omega
      have fit : j≤cut := by dsimp [j]; omega
      rw [←date]
      exact suffixVisits j fit
  refine ⟨same,mounted.2.1,mounted.2.2.1,mounted.2.2.2,suffixVisits,allVisits,?_,work⟩
  intro t cap z rs observed
  have hitPair := Option.some.inj ((work t cap).symm.trans observed)
  have pairState := congrArg Prod.fst hitPair
  have hitState : wrap (actual t)=z :=pairState
  rw [←hitState]
  exact allVisits t cap

end TwoTapes.Physical.Preparation
