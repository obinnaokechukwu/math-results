module
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualR6EpochSentinelCallerMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact code1 caller rows of the once chosen complete decoded physical table. -/
theorem texActualSelectedCompleteFixedFirstCallerRowsMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat):
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let b:=UnitRulerB X.base
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let D:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
       X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
       X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let peek:=lift (texActualR6PeekModeMaterial 0 W)
    let reset:=lift (texActualR6FirstResetModeMaterial 0 W 0)
    let code:=texActualLaneGuideCallerCode (texEpochRecordGuidePos X.C.hPositive)
    (∀ (x:Fin A) (y:Fin D),S returned x y=⟨peek,x,y,.stay,.left⟩) ∧
    (∀ (x:Fin A) (y:Fin D),code y=1 → S peek x y=⟨reset,x,y,.stay,.right⟩) := by
  intro a b A D W pos close S lift returned peek reset code
  let old:Table 0 A D:=fun i=>Fin.elim0 i
  let baseRest:=texActualSelectedCompleteFixedCoreFallbackMaterial (texActualR6CoreExtraMaterial W) A D
  let hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)):=Nat.mul_pos (Nat.mul_pos X.B.hb (by decide)) (by decide)
  let q:=0
  let blocks:=k+10
  let movingCopy:=texOriginalActualMovingFullReturnCount K k+20
  let movingFit:=texActualDetectorAllFitCount k
  let movingShift:=texOriginalActualAllSuccessfulShiftCount k
  let movingWrite:=112+(k+116)*(k-1+1)
  let allLanes:=k*(315+2*k)+10
  let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
  let rawFull:=texActualSelectedFullStartupRawTable X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr hs X.B.hinner
    (texFixedActualOriginalPrepared116Material X.A.ha X.A.hA X.C.pPositive X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr hs X.B.hinner) blocks K
  let full:=texActualR6EnlargedCleanGuidedFullStartupMaterial X.C.D X.C.hPositive blocks rawFull
    (fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide : 0<2) w))))
  let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
  let home:=texActualSelectedStartupHomeMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
  let oldA:=texActualParkedASeekMaterial (b:=D) (fun w : Fin A=>home (stationarySlotOld (by decide : 0<2) w)) .reverse
  let gr:=texEpochRecordGuidePos X.C.hPositive
  let highB:=fun w : Fin D=>rulerHighBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
  let H:=texRefinedActualPostAllocatorRightCornerTable (a:=A) highB
  let longLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texPreparedChildRawA X.A.hA X.C.pPositive (stationarySlotOld (by decide : 0<2) w)))
  let longHi:=fun w : Fin A=>rulerHighBit (unitRulerBits (texPreparedChildRawA X.A.hA X.C.pPositive (stationarySlotOld (by decide : 0<2) w)))
  let shortLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide : 0<2) w)))
  let shortHi:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide : 0<2) w)))
  let B:=texRefinedActualReverseTwoSidedBpBank X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr blocks longLo longHi shortLo shortHi
  let restLater:=texActualSelectedEnlargedCompleteControllerRestMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
    blocks K allLanes ingress baseRest
  let hLane:0<W.lanes:=hk
  let hFirstWidth:13≤W.epochAllLaneModes:=texActualFirstOrderAllLaneRoomMaterial k hk
  let firstOrder:=texActualSelectedFirstOrderTableMaterial hk X.C.D X.C.hPositive X.C.pPositive X.A.ha X.A.hA X.B.hd X.B.hh X.B.hr X.C.E
  let allWidth:W.epochAllLaneModes=k*(315+2*k)+10:=rfl
  let fallback:=texActualR6SelectedAllLanePhysicalRestMaterial W hk allWidth X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.D X.C.hPositive X.C.E X.blank restLater
  let rest:=texActualR6FirstOrderPrefixSuffixMaterial W hFirstWidth firstOrder fallback
  let local79:=texActualFirstReturnSelectedCue79TableMaterial hk X.C.D X.C.hPositive X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.A.hN X.A.hw X.A.ha X.A.hA X.B.hd X.B.hh X.B.hr X.C.E
  let firstOrderEntry:=texActualR6FirstOrderEntryMaterial q W hFirstWidth
  let restDirect:=texActualR6Cue79ReturnDirectMaterial W hLane local79 (44:Fin 79) (78:Fin 79) firstOrderEntry rest
  let next:=texActualR6Cue79ReturnEmbedIndexMaterial W hLane 0
  let width:texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k:=rfl
  let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial X.C.pPositive X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive hk X.C.D X.C.E
  let ingressEntry:=texActualR6FirstIngressEntryMaterial W width
  let suffix:=texActualR6FirstIngressSuffixMaterial W width C rest
  let resetPut:=texActualFirstReturnRepaintPutMaterial (r:=X.C.p) (a:=a) X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
  let bBits:=texActualFirstReturnSelectedBShortBitsMaterial (p:=X.C.p) (b:=b) (g:=X.C.h) X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr X.C.hPositive
  let loB:=fun w : Fin D=>rulerLowBit (bBits w)
  let hiB:=fun w : Fin D=>rulerHighBit (bBits w)
  let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=X.C.p) (a:=a) X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
  let lowA:=fun w : Fin A=>rulerLowBit (aBits w)
  let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
  let direct:=texActualR6FirstResetDirectMaterial W resetPut loB hiB lowA next restDirect
  let movingEntry:Fin W.movingCopy:=⟨0,by change 0<texOriginalActualMovingFullReturnCount K k+20; omega⟩

  let T:=texActualSelectedCompleteFixedEpochBanksChoiceMaterial X
  let rootEntry:=texActualR6PreparedModeMaterial 0 W
  let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) X.A.ha X.B.hinner
    (fun _=>false) (fun _=>false) (fun _=>false)
  let base:=texPreparedBankCountCodec X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr raw
  let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base X.C.hPositive)
  let token:=fun w=>U.token (U.keepB w)
  let low:=texActualSelectedStartupSlotLowMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
  let done:=texActualR6StartupSentinelHomeEpochMaterial 0 pos.count close.count W 1
  have rows:=texActualR6EpochSentinelNonrootRowsMaterial W gr X.B.hd X.B.hr old full allocatorStop oldA H B ingressEntry direct suffix
    repaintStart movingEntry token T rootEntry 0 0 (by decide) (by decide)
    (texActualR6StartupSentinelProducerLocalMaterial W allocatorStop)
    (texActualR6StartupSentinelHomeLocalMaterial W 0) done home low
  refine ⟨rows.2.2.1,?_⟩
  intro x y authored
  have row:=rows.2.2.2 x y (show code y≠0 by rw [authored]; decide)
  change S peek x y=⟨lift (texActualThreeReturnResume (texActualR6CoreModeMaterial 0 W 5 repaintStart)
    (texActualR6CoreModeMaterial 0 W 10 movingEntry) (texActualR6CoreModeMaterial 0 W 3 repaintStart)
    (texActualR6RejectModeMaterial 0 W) (code y)),x,y,.stay,.right⟩ at row
  rw [authored] at row
  have selected : lift (texActualThreeReturnResume (texActualR6CoreModeMaterial 0 W 5 repaintStart)
    (texActualR6CoreModeMaterial 0 W 10 movingEntry) (texActualR6CoreModeMaterial 0 W 3 repaintStart)
    (texActualR6RejectModeMaterial 0 W) 1)=reset := by
    unfold texActualThreeReturnResume
    rw [ite_eq_left rfl]
    rfl
  rw [selected] at row
  exact row

end TwoTapes.Physical.Preparation
