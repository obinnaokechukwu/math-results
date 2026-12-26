module
public import WindowTexActualSelectedCompleteFixedFirstIngressCallerAndShortAtKnownRawStopMaterial
public import WindowTexActualSelectedFullStartupOuterKnownStopBillCapMaterial
public import WindowTexActualEnlargedRecursiveStartupGrantsFromFrameInputMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual selected complete fixed timeline startupPaid is exactly the already observed raw first-stop plus physical home/corner and Bp author. The original current I1 yields the true startup leases; the observed stop is the timeline one. No new pack or strict child is selected. -/
theorem texActualSelectedCompleteFixedStartupTimelineBillCapMaterial {k g K:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (_coins:CoinTable)
    (s epochStart row:Nat) (positive:0<s) (Kroom:8≤K) (A1 Bp:Int)
    (logical:TexActualVirtualRecordMaterial k g) (ordinal _coin cursor:Nat)
    (_latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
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
    let _S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let _gr:=texEpochRecordGuidePos X.C.hPositive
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
    let _returned:=lift (texActualR6ReturnedModeMaterial 0 W)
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

    ∀ startupPaid:Nat, startupPaid=preCut → startupPaid≤(4*(k+10)+2*K+115)*L := by
  intro a b A BSize W pos close Q S gr raw base U V token first last high lift zero entry _returned hs rawFull oldFull allocatorStop
    c input observed rawSeed firstOld hitOld L e m preCut startupPaid clockEq
  have grants:=texActualEnlargedRecursiveStartupGrantsFromFrameInputMaterial zero entry high token first last U V source epochStart row s K
    positive Kroom A1 Bp c logical ordinal cursor ownsA ownsB writesA writesB input
  obtain ⟨frameA,frameB,countGrant,stripeGrant,shelfGrant,trimGrant,corridor,deposit,author,navGrant,_room,_guideGrant⟩:=grants
  let localSeed:=phaseSpliceView (0:Fin 116) c
  let cRaw:=texActualSelectedOuterStartupProject X.C.hPositive localSeed
  have header:unaryCountHeader base cRaw.tapeB cRaw.headB s:=by
    intro i hi
    have h:=input.2.1.header i hi
    rw [←input.2.1.poseB] at h
    exact h
  have cap:=texActualSelectedFullStartupOuterKnownStopBillCapMaterial X.C.hPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr hs X.B.hinner c (k+10) K s positive (by omega)
    ownsA ownsB writesA writesB writesB writesB writesB writesB writesA
    header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant observed firstOld hitOld
  rw [clockEq]
  exact cap

end TwoTapes.Physical.Preparation
