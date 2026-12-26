module
public import WindowTexActualR6EpochSentinelCueOnlyMovingPrefixCoveredMaterial
public import WindowTexActualR6MountedMovingRangeSubBankMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact genuine mounted moving preparation/incoming paid prefixes
on the distinct cue-only fixed program whose actual range8 fallback
was chosen from outset. All rows and producing terminal retags use
native exact coverage, actual first terminal absence only. -/
theorem texActualR6EpochSentinelCueOnlyMovingPrefixPaidMaterial {q p a b k g r opening closing n8 : Nat}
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
    (prep:TexActualR6MovingPreparationBanksMaterial W.lanes (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (incoming:Table (texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1+1)) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (direct rest : Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (np8 : 0<n8) (room8 : n8≤W.epochAllLaneModes)
    (bank8 : Table n8 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (hOrder : 13≤W.epochAllLaneModes)
    (order : Table 13 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (token : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (home rootLow : Fin (TexSelectedAllocatorFullA p a)→Bool)
    (id : Fin 4)
    (c : Configuration (texActualR6MovingPrefixDescriptorMaterial (q:=q) W prep incoming id).n
      (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (paid : Nat)
    (early : let bank:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W prep incoming id
      ∀ t<paid,bank.exit (run bank.bank c t).state=none) :
    let entry:=texActualR6FirstIngressEntryMaterial W ingressWidth
    let preRest:=texActualR6MovingPrefixSuffixMaterial W prep incoming rest
    let postRest:=texActualR6MovingPostSuffixMaterial W postWidth post preRest
    let fitShift:=texActualR6MovingFitShiftSuffixMaterial W fitWidth shiftWidth postWidth hk hp hd hh hr hg D E
      low high slotLow parentRight highB lowB postRest
    let fallback:=texActualR6AllLanePhysicalRestMaterial W np8 room8 bank8 fitShift
    let orderRest:=texActualR6FirstOrderPrefixSuffixMaterial W hOrder order fallback
    let suffix:=texActualR6FirstIngressSuffixMaterial W ingressWidth C orderRest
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
    let bank:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W prep incoming id
    let output:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W bank.range bank.off bank.room bank.exit i)
    let seed:=texActualMovingRetagCfgMaterial output c
    (∀ t≤paid,run S seed t=texActualMovingRetagCfgMaterial output (run bank.bank c t)) ∧
    (∀ t<paid,(run S seed t).state≠lift zero) := by
  intro entry preRest postRest fitShift fallback orderRest suffix core lift peek zero prod live done code S bank output seed
  have range:bank.range=(9:Fin 23)∨bank.range=(16:Fin 23):=by
    have vals:id.val=0∨id.val=1∨id.val=2∨id.val=3:=by have hi:=id.isLt; omega
    rcases vals with z0|z1|z2|z3
    · have eq:id=(0:Fin 4):=Fin.ext z0
      subst id
      exact Or.inl rfl
    · have eq:id=(1:Fin 4):=Fin.ext z1
      subst id
      exact Or.inl rfl
    · have eq:id=(2:Fin 4):=Fin.ext z2
      subst id
      exact Or.inl rfl
    · have eq:id=(3:Fin 4):=Fin.ext z3
      subst id
      exact Or.inr rfl
  have outer:=texActualR6EpochSentinelCueOnlyMovingPrefixCoveredMaterial W fitWidth shiftWidth postWidth ingressWidth
    hk hp hd hh hr hg D E low high slotLow parentRight highB lowB old full allocatorStop oldA H B C post prep incoming direct rest
    np8 room8 bank8 hOrder order repaintStart movingEntry token T rootEntry home rootLow bank.range range
  have localRows:=texActualR6MovingPrefixSuffixExactRowMaterial W prep incoming rest id
  exact texActualR6MountedMovingRangeSubBankMaterial W bank.range bank.off bank.room bank.bank bank.exit preRest lift S (lift zero)
    outer.1 outer.2 localRows c paid early

end TwoTapes.Physical.Preparation
