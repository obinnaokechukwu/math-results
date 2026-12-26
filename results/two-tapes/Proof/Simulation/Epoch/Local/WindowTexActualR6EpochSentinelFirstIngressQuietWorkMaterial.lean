module
public import WindowTexActualR6EpochSentinelFirstIngressPaidMaterial
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The true locally measured first-direct ingress, mounted in
range14 of the actual fixed S, is an ordinary old quiet segment of
the same split physical Work program. The unit program itself is a
fixed finite constructor input, and is *not* run before the actual
zero producing cut. Quiet reports and source/coin/cursor are genuine
old Work outputs. No extra tick is attached to either exit. -/
theorem texActualR6EpochSentinelFirstIngressQuietWorkMaterial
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
    (home low : Fin a→Bool)
    (launch : Fin u) (high : Fin (2*a)→Bool)
    (unit : OriginalPaperPreWorkProgram 2 lanes (TexUnitMountedControl u v lanes gamma)
      (TexTwoTapeOriginalWord (2*a) (r*TexActualR6DecoderRawBMaterial p b)) (Fin gamma))
    (fixed : Fin v)
    (source : CommandSchedule (OriginalPaperParallelAction lanes (Fin gamma)))
    (coins : CoinTable) (ordinal coin cursor cut : Nat)
    (latch : Option (LatchedInput (OriginalPaperParallelAction lanes (Fin gamma))))
    (c : Configuration (texActualR6FirstDirectIngressModeCountMaterial k) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (positive : 0<cut)
    (first : ∀ t<cut,
      (run (texActualR6FirstDirectFixedIngressTableMaterial C) c t).state≠texActualR6FirstDirectPositiveTerminalMaterial k ∧
      (run (texActualR6FirstDirectFixedIngressTableMaterial C) c t).state≠texActualR6FirstDirectZeroTerminalMaterial k) :
    let entry:=texActualR6FirstIngressEntryMaterial W width
    let suffix:=texActualR6FirstIngressSuffixMaterial W width C rest
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B entry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let mode:=fun i=>lift (texActualR6FirstIngressLocalModeMaterial q W width i)
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let returned:=texActualR6ReturnedModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    let seed : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
        (2*a) (r*TexActualR6DecoderRawBMaterial p b):=⟨mode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let P:=texUnitSplitOriginalProgram S (lift zero) (lift returned) launch high unit
    let R:=run S seed
    let wrap (x : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
      (2*a) (r*TexActualR6DecoderRawBMaterial p b)):=texActualNonrootPhysicalWrap (u:=u) x fixed ordinal coin cursor latch
    ∀ t≤cut,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap seed)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t) := by
  intro entry suffix core lift mode peek zero returned prod live done code S seed P R wrap
  have paid:=texActualR6EpochSentinelFirstIngressPaidMaterial W gr hd hr old full allocatorStop oldA H B width C
    direct rest repaintStart movingEntry token T rootEntry home low c cut positive first
  have away : ∀ t<cut,(R t).state≠lift zero :=paid.2.1
  exact texActualFixedOldQuietPhysicalPrefixMaterial S (lift zero) (lift returned) launch high unit fixed seed source coins
    ordinal coin cursor cut latch away

end TwoTapes.Physical.Preparation
