module
public import WindowTexActualR6EpochSentinelFirstResetPaidMaterial
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual complete first reset as an ordinary quiet Work prefix
on the same literal epoch/sentinel physical table. No source, coin,
ordinal or cursor movement occurs during the measured reset. -/
theorem texActualR6EpochSentinelFirstResetQuietWorkMaterial {q a p b r opening closing u v lanes gamma : Nat}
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
    (home low : Fin a→Bool)
    (launch : Fin u) (high : Fin (2*a)→Bool)
    (unit : OriginalPaperPreWorkProgram 2 lanes (TexUnitMountedControl u v lanes gamma)
      (TexTwoTapeOriginalWord (2*a) (r*TexActualR6DecoderRawBMaterial p b)) (Fin gamma))
    (fixed : Fin v)
    (source : CommandSchedule (OriginalPaperParallelAction lanes (Fin gamma)))
    (coins : CoinTable) (ordinal coin cursor : Nat)
    (latch : Option (LatchedInput (OriginalPaperParallelAction lanes (Fin gamma))))
    (c : Configuration ((3+(W.slotFactor+1))+7) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (cut : Nat) (positive : 0<cut)
    (first : ∀ t<cut,(run (texActualFirstReturnResetBankMaterial W.slotFactor put loB hiB lowA) c t).state≠texActualR6FirstResetStopMaterial W)
    (hit : (run (texActualFirstReturnResetBankMaterial W.slotFactor put loB hiB lowA) c cut).state=texActualR6FirstResetStopMaterial W) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
    let direct:=texActualR6FirstResetDirectMaterial W put loB hiB lowA next rest
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry
      direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let mode:=fun i=>lift (texActualR6FirstResetModeMaterial q W i)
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
  intro E repaintStart direct core lift mode peek zero prod live done code S seed returned P R wrap
  have paid:=texActualR6EpochSentinelFirstResetPaidMaterial W gr hd hr old full allocatorStop oldA H B
    ingressEntry put loB hiB lowA next rest suffix movingEntry token T rootEntry home low c cut positive first hit
  have away : ∀ t<cut,(R t).state≠lift zero :=paid.2.1
  exact texActualFixedOldQuietPhysicalPrefixMaterial S (lift zero) (lift returned) launch high unit fixed seed source coins
    ordinal coin cursor cut latch away

end TwoTapes.Physical.Preparation
