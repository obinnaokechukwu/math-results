module
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualSelectedFixedR6FirstResetFromActualResumeMaterialAndNonreturn
public import WindowTexActualHeaderDigitObserverFactorsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Exact code1 caller rows of the once chosen complete decoded physical table. -/
theorem texActualSelectedCompleteFixedFirstResetPhysicalPhaseMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat) (Kroom:8≤K)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (B0:Int) (m:Nat) (mp:0<m) (ownsA ownsB navA:Int→Prop):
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
    let resetMode:=lift (texActualR6FirstResetModeMaterial 0 W 0)
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let resetPaid:=2+K*m+(K*m+(m-(if K%2=0 then m-1 else 0))+2)
    let Aobs:=texActualRootSelectedDeepAReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let Bobs:=texActualHeaderDigitObserveMaterial X.B.hd X.B.hr (texEpochRecordGuidePos X.C.hPositive)
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    ∀ (resumed:Configuration (0+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial pos.count close.count+1) A D),
    resumed.state=resetMode →
    resumed.headB=B0+Int.ofNat (m+1) →
    (∀ i≤2,ownsB (resumed.headB-Int.ofNat i)) →
    (∀ i<K*m,ownsA (resumed.headA+Int.ofNat i)∧navA (resumed.headA+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i)) →
    (∀ i<m,let bits:=texActualFirstReturnSelectedBShortBitsMaterial X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr X.C.hPositive (resumed.tapeB (B0+Int.ofNat i))
      rulerLowBit bits=decide (i=0)∧rulerHighBit bits=decide (i+1=m)) →
    let wrap:=fun x=>texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    (∀t≤resetPaid,Work t (wrap resumed)=some (wrap (run S resumed t),texTwoTapeOriginalQuietReports (run S resumed) cursor ordinal 0 t)) ∧
    (∀t≤resetPaid,(∀z,Aobs ((run S resumed t).tapeA z)=Aobs (resumed.tapeA z)) ∧
      (∀z,Bobs ((run S resumed t).tapeB z)=Bobs (resumed.tapeB z)) ∧ (run S resumed t).state≠returned) :=by
  intro a b A D W pos close S lift returned resetMode P resetPaid Aobs Bobs Work resumed atMode pose approach leaseA leaseB short wrap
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
  let _direct:=texActualR6FirstResetDirectMaterial W resetPut loB hiB lowA next restDirect
  let movingEntry:Fin W.movingCopy:=⟨0,by change 0<texOriginalActualMovingFullReturnCount K k+20; omega⟩

  let T:=texActualSelectedCompleteFixedEpochBanksChoiceMaterial X
  let rootEntry:=texActualR6PreparedModeMaterial 0 W
  have Kpos:0<K:=(by decide:0<8).trans_le Kroom
  have measured:=texActualSelectedFixedR6FirstResetFromActualResumeMaterialAndNonreturn W X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    X.B.hb X.B.hB X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive X.B.hinner X.C.E old full allocatorStop H B ingressEntry
    restDirect suffix next movingEntry T rootEntry X.blank X.coldB source coins (0:Fin 1) ordinal coin cursor latch B0 m mp Kpos
    ownsA ownsB navA resumed atMode pose approach leaseA leaseB short
  obtain ⟨_,_,_,_,bHeld,aHeld,_,_,_,quiet,safe⟩:=measured
  refine ⟨quiet,?_⟩
  intro t ht
  have tapeB : (run S resumed t).tapeB=resumed.tapeB := (bHeld t ht).1
  exact ⟨fun z=>(aHeld t ht z).2,fun z=>congrArg Bobs (congrFun tapeB z),safe t ht⟩

end TwoTapes.Physical.Preparation
