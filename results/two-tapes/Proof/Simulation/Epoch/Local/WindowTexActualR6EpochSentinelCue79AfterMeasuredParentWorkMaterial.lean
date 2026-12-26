module
public import WindowTexActualR6EpochSentinelCue79ReturnPaidMaterial
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
public import WindowTexActualRunWorkPrefixJoinMaterial
public import WindowTexOriginalMeasuredWriteBankAppend

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual complete first returned copyback as an ordinary quiet Work prefix
on the same literal epoch/sentinel physical table. No source, coin,
ordinal or cursor movement occurs during the measured return. -/
theorem texActualR6EpochSentinelCue79ReturnQuietWorkMaterial {q a p b r opening closing u v lanes gamma : Nat}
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
    (home low : Fin a→Bool)
    (launch : Fin u) (high : Fin (2*a)→Bool)
    (unit : OriginalPaperPreWorkProgram 2 lanes (TexUnitMountedControl u v lanes gamma)
      (TexTwoTapeOriginalWord (2*a) (r*TexActualR6DecoderRawBMaterial p b)) (Fin gamma))
    (fixed : Fin v)
    (source : CommandSchedule (OriginalPaperParallelAction lanes (Fin gamma)))
    (coins : CoinTable) (ordinal coin cursor : Nat)
    (latch : Option (LatchedInput (OriginalPaperParallelAction lanes (Fin gamma))))
    (c : Configuration 79 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (cut : Nat) (positive : 0<cut)
    (first : ∀ t<cut,(run localBank c t).state≠zeroStop ∧ (run localBank c t).state≠positiveStop)
    (hit : (run localBank c cut).state=zeroStop ∨ (run localBank c cut).state=positiveStop) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
    let returnDirect:=texActualR6Cue79ReturnDirectMaterial W hLane localBank zeroStop positiveStop next rest
    let direct:=texActualR6FirstResetDirectMaterial W put loB hiB lowA (texActualR6Cue79ReturnEmbedIndexMaterial W hLane 0) returnDirect
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry
      direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let mode:=fun i=>lift (texActualR6Cue79ReturnModeMaterial q W hLane i)
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    let seed : Configuration ((q+texActualR6CoreExtraMaterial W)+E+1) (2*a) (r*TexActualR6DecoderRawBMaterial p b):=
      ⟨mode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let returned:=texActualR6ReturnedModeMaterial q W
    let P:=texUnitSplitOriginalProgram S (lift zero) (lift returned) launch high unit
    let R:=run S seed
    let wrap (x : Configuration ((q+texActualR6CoreExtraMaterial W)+E+1)
      (2*a) (r*TexActualR6DecoderRawBMaterial p b)):=texActualNonrootPhysicalWrap (u:=u) x fixed ordinal coin cursor latch
    ∀ t≤cut,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap seed)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t) := by
  intro E repaintStart returnDirect direct core lift mode peek zero prod live done code S seed returned P R wrap
  have paid:=texActualR6EpochSentinelCue79ReturnPaidMaterial W hLane gr hd hr old full allocatorStop oldA H B
    ingressEntry put loB hiB lowA localBank zeroStop positiveStop next nextApart rest suffix movingEntry token T rootEntry home low c cut positive first hit
  have away : ∀ t<cut,(R t).state≠lift zero :=paid.2.1
  exact texActualFixedOldQuietPhysicalPrefixMaterial S (lift zero) (lift returned) launch high unit fixed seed source coins
    ordinal coin cursor cut latch away

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Continue the true reached parent Work on the same chosen R6
cue79 table. The strictly smaller child is already in the prior
paid receipt; no new child or local trace is chosen here. The
actual measured local bank and its true physical prefix mount
produce the exact quiet report suffix, actual next control, and
all-prefix ownership after concatenation of the original Work. -/
theorem texActualR6EpochSentinelCue79AfterMeasuredParentWorkMaterial {q a p b r opening closing u v lanes gamma : Nat}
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
    (home low : Fin a→Bool)
    (launch : Fin u) (high : Fin (2*a)→Bool)
    (unit : OriginalPaperPreWorkProgram 2 lanes (TexUnitMountedControl u v lanes gamma)
      (TexTwoTapeOriginalWord (2*a) (r*TexActualR6DecoderRawBMaterial p b)) (Fin gamma))
    (fixed : Fin v)
    (source : CommandSchedule (OriginalPaperParallelAction lanes (Fin gamma)))
    (coins : CoinTable) (ordinal coin cursor : Nat)
    (latch : Option (LatchedInput (OriginalPaperParallelAction lanes (Fin gamma))))
    (c : Configuration 79 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (cut : Nat) (positive : 0<cut)
    (first : ∀ t<cut,(run localBank c t).state≠zeroStop ∧ (run localBank c t).state≠positiveStop)
    (hit : (run localBank c cut).state=zeroStop ∨ (run localBank c cut).state=positiveStop)
    (ownsA ownsB : Int → Prop)
    (measured : TexOriginalMeasuredWriteBank localBank c cut (run localBank c cut) ownsA ownsB) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
    let returnDirect:=texActualR6Cue79ReturnDirectMaterial W hLane localBank zeroStop positiveStop next rest
    let direct:=texActualR6FirstResetDirectMaterial W put loB hiB lowA (texActualR6Cue79ReturnEmbedIndexMaterial W hLane 0) returnDirect
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry
      direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let mode:=fun i=>lift (texActualR6Cue79ReturnModeMaterial q W hLane i)
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    let seed : Configuration ((q+texActualR6CoreExtraMaterial W)+E+1) (2*a) (r*TexActualR6DecoderRawBMaterial p b):=
      ⟨mode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let returned:=texActualR6ReturnedModeMaterial q W
    let P:=texUnitSplitOriginalProgram S (lift zero) (lift returned) launch high unit
    let R:=run S seed
    let wrap (x : Configuration ((q+texActualR6CoreExtraMaterial W)+E+1)
      (2*a) (r*TexActualR6DecoderRawBMaterial p b)):=texActualNonrootPhysicalWrap (u:=u) x fixed ordinal coin cursor latch
    ∀ (prior : Nat) (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl ((q+texActualR6CoreExtraMaterial W)+E+1) u v lanes gamma))
      (TexTwoTapeOriginalWord (2*a) (r*TexActualR6DecoderRawBMaterial p b)) (OriginalPaperParallelAction lanes (Fin gamma)))
      (before : List (TrailingReport 2 (OriginalPaperParallelAction lanes (Fin gamma)) (Fin lanes → Fin gamma))),
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins prior start=some (wrap seed,before) →
    (∀ t≤prior,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
      ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) →
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins (prior+cut) start=
      some (wrap (R cut),before++texTwoTapeOriginalQuietReports R cursor ordinal 0 cut) ∧
    (∀ t≤prior+cut,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
      ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
    (R cut).state=lift next ∧
    (R cut).tapeA=(run localBank c cut).tapeA ∧ (R cut).tapeB=(run localBank c cut).tapeB ∧
    (R cut).headA=(run localBank c cut).headA ∧ (R cut).headB=(run localBank c cut).headB :=by
  intro E repaintStart returnDirect direct core lift mode peek zero prod live done code S seed returned P R wrap prior start before priorWork priorFence
  have physical:=texActualR6EpochSentinelCue79ReturnPaidMaterial W hLane gr hd hr old full allocatorStop oldA H B
    ingressEntry put loB hiB lowA localBank zeroStop positiveStop next nextApart rest suffix movingEntry token T rootEntry home low c cut positive first hit
  have quiet:=texActualR6EpochSentinelCue79ReturnQuietWorkMaterial W hLane gr hd hr old full allocatorStop oldA H B
    ingressEntry put loB hiB lowA localBank zeroStop positiveStop next nextApart rest suffix movingEntry token T rootEntry home low launch high unit fixed
    source coins ordinal coin cursor latch c cut positive first hit
  have quietActual (t : Nat) (ht : t≤cut) : texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap seed)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t) :=quiet t ht
  have localFence : ∀ t≤cut,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap seed)=some (z,rs) →
      ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1) :=by
    intro t ht z rs actual
    have eq : wrap (R t)=z :=congrArg Prod.fst (Option.some.inj ((quietActual t ht).symm.trans actual))
    rw [←eq]
    change ownsA (R t).headA ∧ ownsB (R t).headB
    have headA : (R t).headA=(run localBank c t).headA :=congrArg Configuration.headA (physical.1 t ht)
    have headB : (R t).headB=(run localBank c t).headB :=congrArg Configuration.headB (physical.1 t ht)
    rw [headA,headB]
    exact measured.visits t ht
  have joined:=texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P) source coins prior cut start (wrap seed) (wrap (R cut)) before
    (texTwoTapeOriginalQuietReports R cursor ordinal 0 cut)
    (fun z=>ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) priorWork (quietActual cut le_rfl) priorFence localFence
  have atStop : (R cut).state=lift next :=physical.2.2.2
  have same:=physical.1 cut le_rfl
  exact ⟨joined.1,joined.2,atStop,congrArg Configuration.tapeA same,congrArg Configuration.tapeB same,
    congrArg Configuration.headA same,congrArg Configuration.headB same⟩

end TwoTapes.Physical.Preparation
