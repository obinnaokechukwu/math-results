module
public import WindowTexActualR6EpochSentinelMovingPostCoveredMaterial
public import WindowTexActualR6PostBankDescriptorMaterial
public import WindowTexActualR6MountedMovingPostSubBankMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The genuine measured local post bank is mounted on the actual
same producer-aware sentinel/caller/core table, selected by its
literal original proof descriptor. Every paid physical prefix and
producing terminal retag is preserved; no additional tick. -/
theorem texActualR6EpochSentinelMovingPostPaidMaterial {q p a b k g r opening closing : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (ingressWidth : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k)
    (hk : 0<k) (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high slotLow : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (old : Table q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (full : Table W.startupModes (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (H : Table 3 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (C : TexActualR6FirstDirectFixedBanksMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (post : TexActualR6MovingPostBanksMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (direct rest : Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (token : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (home rootLow : Fin (TexSelectedAllocatorFullA p a)→Bool)
    (id : Fin 9)
    (c : Configuration (texActualR6PostBankDescriptorMaterial (q:=q) W postWidth post id).n
      (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (paid : Nat)
    (early : let bank:=texActualR6PostBankDescriptorMaterial (q:=q) W postWidth post id
      ∀ t<paid,bank.exit (run bank.bank c t).state=none) :
    let entry:=texActualR6FirstIngressEntryMaterial W ingressWidth
    let postRest:=texActualR6MovingPostSuffixMaterial W postWidth post rest
    let fitShift:=texActualR6MovingFitShiftSuffixMaterial W fitWidth shiftWidth postWidth hk hp hd hh hr hg D E
      low high slotLow parentRight highB lowB postRest
    let suffix:=texActualR6FirstIngressSuffixMaterial W ingressWidth C fitShift
    let core:=texActualR6CoreDispatchedRowsMaterial W (texEpochRecordGuidePos hg) hd hr old full allocatorStop oldA H B
      entry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize r) (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (texEpochRecordGuidePos hg)
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home rootLow
    let bank:=texActualR6PostBankDescriptorMaterial (q:=q) W postWidth post id
    let output:=fun i=>lift (texActualR6MovingPostSubRetagMaterial q W bank.off bank.room bank.exit i)
    let seed:=texActualMovingRetagCfgMaterial output c
    (∀ t≤paid,run S seed t=texActualMovingRetagCfgMaterial output (run bank.bank c t)) ∧
    (∀ t<paid,(run S seed t).state≠lift zero) := by
  intro entry postRest fitShift suffix core lift peek zero prod live done code S bank output seed
  have outer:=texActualR6EpochSentinelMovingPostCoveredMaterial W fitWidth shiftWidth postWidth ingressWidth
    hk hp hd hh hr hg D E low high slotLow parentRight highB lowB old full allocatorStop oldA H B C post direct rest
    repaintStart movingEntry token T rootEntry home rootLow
  have localRows:=texActualR6PostBankDescriptorRowsMaterial W postWidth post id rest
  exact texActualR6MountedMovingPostSubBankMaterial W bank.off bank.room bank.bank bank.exit postRest lift S (lift zero)
    outer.1 outer.2 localRows c paid early

end TwoTapes.Physical.Preparation
