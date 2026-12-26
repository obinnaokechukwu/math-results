module
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualEnlargedRecursiveStartupGrantsFromFrameInputMaterial
public import WindowTexActualSelectedFirstPreObservedFieldsAtKnownRawStopMaterial
public import WindowTexActualSelectedFirstPreProperAtKnownRawStopMaterial
public import WindowTexActualSelectedStartupStationaryEndpointAtKnownRawStopMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual original first-pre observations and proper return on the
once chosen complete fixed decoded controller at the already earned
raw first-stop date. Actual I1 rectangles yield the genuine startup
physical grants. Same program and actual deterministic prefix,
without another child or per-frame table election. -/
theorem texActualSelectedCompleteFixedFirstPreFieldsProperAtKnownStopMaterial {k g K:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s epochStart row:Nat) (positive:0<s) (Kroom:8≤K) (A1 Bp:Int)
    (logical:TexActualVirtualRecordMaterial k g) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB:Int→Prop):
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let b:=UnitRulerB X.base
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let BSize:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
       X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
       X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let Q:=0+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial pos.count close.count+1
    let S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let gr:=texEpochRecordGuidePos X.C.hPositive
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) X.A.ha X.B.hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base X.C.hPositive)
    let V:=texNestedChildRecordView X.C.pPositive (⟨fun d l=>(X.C.E d l).1,fun d l=>(X.C.E d l).2⟩ : TexStationaryRecordView X.C.p k g)
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let high:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide:0<2) w)))
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let entry:=lift (texActualR6PreparedModeMaterial 0 W)
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)):=Nat.mul_pos (Nat.mul_pos X.B.hb (by decide)) (by decide)
    let rawFull:=texActualSelectedFullStartupRawTable X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive
      X.B.hB X.B.hd X.B.hr hs X.B.hinner
      (texFixedActualOriginalPrepared116Material X.A.ha X.A.hA X.C.pPositive X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr hs X.B.hinner) (k+10) K
    let oldFull:=texActualSelectedOuterStartupTable X.C.hPositive rawFull
    let allocatorStop:=texActualSelectedCompleteFixedAllocatorStopChoiceMaterial k K
    ∀(c:Configuration Q A BSize),
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K (k+10+15)
      A1 Bp c logical ordinal cursor ownsA ownsB writesA writesB →
    ∀ observed:Nat,
    let rawSeed:=texActualSelectedFullStartupOuterSeed (k+10) K (phaseSpliceView (0:Fin 116) c)
    (∀t<observed,(run oldFull rawSeed t).state≠allocatorStop) →
    (run oldFull rawSeed observed).state=allocatorStop →
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let preCut:=(observed+1)+(K*L+((if K%2=0 then 1 else m)+1))+
      ((1+((k+10+2)*(m+m)+4*(L+L))+(s+1))+1)
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m)
    let center:=fun _ : Fin k=>2*L
    let stageLen:=((Bc-2)-Bp).toNat+1
    let stageCut:=(1+(4*m+2))+((4*m+1)+((Bc-2-Bp).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let stagePaid:=stageLen+(stageCut+(List.ofFn bill).sum)
    let aTime:=((Bc-1)-(Bp+Int.ofNat s)).toNat+1+1
    let pTime:=(s+1)+(e+(e+e))+s
    let branchPaid:=if e=0 then aTime+11+2 else pTime+aTime+(e+(e+e)+2+e)+(n+(n+n+(e+e)))
    let ingressPaid:=stagePaid+1+branchPaid
    let observe:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive
    (∀t≤preCut+ingressPaid,∀z,texActualRootSelectedDeepAReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive ((run S c t).tapeA z)=
      texActualRootSelectedDeepAReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive (c.tapeA z)) ∧
    (∀t≤preCut+ingressPaid,∀i<s,texActualHeaderDigitObserveMaterial X.B.hd X.B.hr gr ((run S c t).tapeB (Bp+Int.ofNat i))=
      texActualHeaderDigitObserveMaterial X.B.hd X.B.hr gr (c.tapeB (Bp+Int.ofNat i))) ∧
    (∀t≤preCut+ingressPaid,(run S c t).state≠returned) ∧
    (∀z,observe (some (.inr ((run S c preCut).tapeB z)))=observe (some (.inr (c.tapeB z)))) :=by
  intro a b A BSize W pos close Q S gr raw base U V token first last high lift zero entry returned hs rawFull oldFull allocatorStop
    c input observed rawSeed firstOld hitOld L e m preCut Bc center stageLen stageCut n bill stagePaid aTime pTime branchPaid ingressPaid observe
  let old:Table 0 A BSize:=fun i=>Fin.elim0 i
  let baseRest:=texActualSelectedCompleteFixedCoreFallbackMaterial (texActualR6CoreExtraMaterial W) A BSize
  let T:=texActualSelectedCompleteFixedEpochBanksChoiceMaterial X
  let rootEntry:=texActualR6PreparedModeMaterial 0 W
  let restLater:=texActualSelectedEnlargedCompleteControllerRestMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB
    X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank (k+10) K (k*(315+2*k)+10) (texActualR6FirstDirectIngressModeCountMaterial k) baseRest
  let hOrder:13≤W.epochAllLaneModes:=texActualFirstOrderAllLaneRoomMaterial k hk
  let firstOrder:=texActualSelectedFirstOrderTableMaterial hk X.C.D X.C.hPositive X.C.pPositive X.A.ha X.A.hA X.B.hd X.B.hh X.B.hr X.C.E
  let fallback:=texActualR6SelectedAllLanePhysicalRestMaterial W hk rfl X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.D X.C.hPositive X.C.E X.blank restLater
  let rest:=texActualR6FirstOrderPrefixSuffixMaterial W hOrder firstOrder fallback
  let local79:=texActualFirstReturnSelectedCue79TableMaterial hk X.C.D X.C.hPositive X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.A.hN X.A.hw X.A.ha X.A.hA X.B.hd X.B.hh X.B.hr X.C.E
  let firstOrderEntry:=texActualR6FirstOrderEntryMaterial 0 W hOrder
  let returnDirect:=texActualR6Cue79ReturnDirectMaterial W hk local79 44 78 firstOrderEntry rest
  let next:=texActualR6Cue79ReturnEmbedIndexMaterial W hk 0
  let resetPut:=texActualFirstReturnRepaintPutMaterial (r:=X.C.p) (a:=a) X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
  let bBits:=texActualFirstReturnSelectedBShortBitsMaterial (p:=X.C.p) (b:=b) (g:=X.C.h) X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr X.C.hPositive
  let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=X.C.p) (a:=a) X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
  let loB:=fun w:Fin BSize=>rulerLowBit (bBits w)
  let hiB:=fun w:Fin BSize=>rulerHighBit (bBits w)
  let lowA:=fun w:Fin A=>rulerLowBit (aBits w)
  let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
  let direct:=texActualR6FirstResetDirectMaterial W resetPut loB hiB lowA next returnDirect
  let movingEntry:Fin W.movingCopy:=⟨0,by change 0<texOriginalActualMovingFullReturnCount K k+20; omega⟩
  have grants:=texActualEnlargedRecursiveStartupGrantsFromFrameInputMaterial zero entry high token first last U V source epochStart row s K
    positive Kroom A1 Bp c logical ordinal cursor ownsA ownsB writesA writesB input
  obtain ⟨frameA,frameB,countGrant,stripeGrant,shelfGrant,trimGrant,corridor,deposit,author,navGrant,room,guideGrant⟩:=grants
  have KPos:0<K:=(by decide:0<8).trans_le Kroom
  have obs:=texActualSelectedFirstPreObservedFieldsAtKnownRawStopMaterial (blocks:=k+10) (K:=K) (q:=0)
    X.C.hPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr
    hs X.B.hinner X.C.D X.C.E hk KPos Kroom source coins s epochStart row (k+10+15) positive rfl A1 Bp logical ordinal coin cursor latch
    ownsA ownsB writesA writesB writesA writesB writesB writesB writesB writesB writesA writesB
    old direct rest repaintStart movingEntry T rootEntry X.blank X.coldB c input frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant room guideGrant
    observed firstOld hitOld
  have proper:=texActualSelectedFirstPreProperAtKnownRawStopMaterial (blocks:=k+10) (K:=K) (q:=0)
    X.C.hPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr
    hs X.B.hinner X.C.D X.C.E hk KPos Kroom source coins s epochStart row (k+10+15) positive rfl A1 Bp logical ordinal coin cursor latch
    ownsA ownsB writesA writesB writesA writesB writesB writesB writesB writesB writesA writesB
    old direct rest repaintStart movingEntry T rootEntry X.blank X.coldB c input frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant room guideGrant
    observed firstOld hitOld
  have station:=texActualSelectedStartupStationaryEndpointAtKnownRawStopMaterial (blocks:=k+10) (K:=K) (q:=0)
    X.C.hPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr
    hs X.B.hinner X.C.D X.C.E hk KPos Kroom source coins s epochStart row (k+10+15) positive rfl A1 Bp logical ordinal coin cursor latch
    ownsA ownsB writesA writesB writesA writesB writesB writesB writesB writesB writesA writesB
    old direct rest repaintStart movingEntry T rootEntry X.blank X.coldB c input frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant room guideGrant
    observed firstOld hitOld
  exact ⟨obs.1,obs.2,proper,station⟩

end TwoTapes.Physical.Preparation
