module
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualSelectedFixedUnitEndpointMaterial
public import WindowTexActualSelectedCompleteFixedCoreStaticMaterial
public import WindowTexActualRootSelectedDeepAReplaceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual unit exponent zero on the once-chosen complete fixed decoded
physical program. The same selected input, finite symbol product and
original unit bank provide the exact native 13-tick I4 endpoint. This is
the constructive unit premise of the local-owner strong induction. -/
theorem texActualSelectedCompleteFixedUnitRecursiveEndpointMaterial {k g K:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (Kroom:8≤K)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (epochStart price row:Nat) (priceEnough:13≤price) (A1 Bp:Int)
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
    let _S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) X.A.ha X.B.hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base X.C.hPositive)
    let V:=texNestedChildRecordView X.C.pPositive (⟨fun d l=>(X.C.E d l).1,fun d l=>(X.C.E d l).2⟩ : TexStationaryRecordView X.C.p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let recordLeft:=texEpochRecordLeftRead X.C.hPositive
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let entry:=lift (texActualR6PreparedModeMaterial 0 W)
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let high:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide:0<2) w)))
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A BSize)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive x)
      | _=>none
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive
    ∀ c:Configuration Q A BSize,
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row 0 K (k+10+15)
      A1 Bp c logical ordinal cursor ownsA ownsB writesA writesB →
    TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
      epochStart price row 0 K (k+10+15) A1 Bp c logical (0:Fin 1) ordinal coin cursor latch ownsA ownsB :=by
  intro a b A BSize W pos close Q S P raw base U V read marked token first last recordLeft lift zero entry returned high permanentA stationaryB c input
  have inj:=@texActualEpochSentinelOldModeInjectiveMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
  have stat:=texActualSelectedCompleteFixedCoreStaticMaterial X hk K
  have distinct:zero≠returned:=fun same=>stat.2.2.1 (inj same)
  exact texActualSelectedFixedUnitEndpointMaterial X.A.hA X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.hPositive
    raw X.C.E hk S zero entry returned distinct high X.blank X.coldB permanentA source coins epochStart price row K (k+10+15)
    priceEnough (by omega) (by omega) A1 Bp c logical ordinal coin cursor latch ownsA ownsB writesA writesB input

end TwoTapes.Physical.Preparation
