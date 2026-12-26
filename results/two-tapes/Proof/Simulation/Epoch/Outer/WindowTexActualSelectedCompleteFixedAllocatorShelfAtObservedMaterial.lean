module
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualSelectedCompleteFixedCoreStaticMaterial
public import WindowTexActualEnlargedRecursiveStartupGrantsFromFrameInputMaterial
public import WindowTexActualSelectedFullStartupStageRawChartsAtKnownStopMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualSelectedCompleteFixedAllocatorShelfAtObservedMaterial {k g K:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (_hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (_coins:CoinTable)
    (s epochStart row:Nat) (positive:0<s) (Kroom:8≤K) (A1 Bp:Int)
    (logical:TexActualVirtualRecordMaterial k g) (ordinal cursor:Nat)
    (ownsA ownsB writesA writesB:Int→ Prop):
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
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) X.A.ha X.B.hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base X.C.hPositive)
    let V:=texNestedChildRecordView X.C.pPositive (⟨fun d l=>(X.C.E d l).1,fun d l=>(X.C.E d l).2⟩ : TexStationaryRecordView X.C.p k g)
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    ∀ (parent:Configuration Q A BSize),
    let zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let entry:=lift (texActualR6PreparedModeMaterial 0 W)
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let high:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide:0<2) w)))
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K (k+10+15)
      A1 Bp parent logical ordinal cursor ownsA ownsB writesA writesB →
    let hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)):=Nat.mul_pos (Nat.mul_pos X.B.hb (by decide)) (by decide)
    let rawFull:=texActualSelectedFullStartupRawTable X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive
      X.B.hB X.B.hd X.B.hr hs X.B.hinner
      (texFixedActualOriginalPrepared116Material X.A.ha X.A.hA X.C.pPositive X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr hs X.B.hinner) (k+10) K
    let oldFull:=texActualSelectedOuterStartupTable X.C.hPositive rawFull
    let allocatorStop:=texActualSelectedCompleteFixedAllocatorStopChoiceMaterial k K
    ∀ observed:Nat,
    let rawSeed:=texActualSelectedFullStartupOuterSeed (k+10) K (phaseSpliceView (0:Fin 116) parent)
    (∀t<observed,(run oldFull rawSeed t).state≠allocatorStop) →
    (run oldFull rawSeed observed).state=allocatorStop →
    ∀i<texShortExponent s,
      let w:=texFixedSecondFirstShortShelf X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr
        (stationarySlotOld (texEpochRecordGuidePos X.C.hPositive) ((run oldFull rawSeed observed).tapeB (Bp+Int.ofNat i)))
      unaryShortShelfActive X.B.hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=texShortExponent s) :=by
  intro a b A BSize W pos close Q raw base U V lift parent zero entry token first last high input hs rawFull oldFull allocatorStop observed rawSeed firstOld hitOld
  have grants:=texActualEnlargedRecursiveStartupGrantsFromFrameInputMaterial zero entry high token first last U V source epochStart row s K
    positive Kroom A1 Bp parent logical ordinal cursor ownsA ownsB writesA writesB input
  obtain ⟨frameA,frameB,countGrant,stripeGrant,shelfGrant,trimGrant,corridor,deposit,author,navGrant,_,_⟩:=grants
  let proj:=texActualSelectedOuterStartupProject X.C.hPositive (phaseSpliceView (0:Fin 116) parent)
  have hdr:unaryCountHeader base proj.tapeB proj.headB s:=by
    intro i hi
    have h:=input.2.1.header i hi
    rw [←input.2.1.poseB] at h
    exact h
  have KPos:0<K:=(by decide:0<8).trans_le Kroom
  have actual:=texActualSelectedFullStartupStageRawChartsAtKnownStopMaterial X.C.hPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
    X.C.pPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr hs X.B.hinner parent (k+10) K s positive KPos observed
    ownsA ownsB writesA writesB writesB writesB writesB writesB writesA hdr
    frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant firstOld hitOld
  intro i hi
  have field:=actual.2.2 i hi
  rw [input.2.1.poseB] at field
  exact field

end TwoTapes.Physical.Preparation
