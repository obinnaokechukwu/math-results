module
public import WindowTexActualSelectedCompleteFixedCoreStaticMaterial
public import WindowTexActualSelectedCompleteEnlargedColdOuterFirstBoundaryMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual once-selected complete enlarged ordinary sentinel
physical table. The root and child prepared/zero/return/peek
indices are the literal current R6 indices. The independent raw
header token and actual selected allocator guide readers are
the same ones used by the verified cold and positive epoch banks. -/
noncomputable def texActualSelectedCompleteFixedSentinelChoiceMaterial {k g : Nat}
    (X : TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (kPos : 0<k) (K : Nat) :=
  let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
  let core:=texActualSelectedCompleteFixedCoreChoiceMaterial X kPos K
  let T:=texActualSelectedCompleteFixedEpochBanksChoiceMaterial X
  let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
  let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
  let extra:=texActualEpochGlobalExtraMaterial pos.count close.count
  let gr:=texEpochRecordGuidePos X.C.hPositive
  let H:=texChildHeaderPackedWriter X.B.hd
  let rawToken:=fun w=>H.token (unitRulerOld X.B.hr (stationarySlotOld gr w))
  let producerOld:=texActualR6CoreModeMaterial 0 W 0
    (texActualR6StartupSentinelProducerLocalMaterial W (texActualSelectedCompleteFixedAllocatorStopChoiceMaterial k K))
  let liveOld:=texActualR6CoreModeMaterial 0 W 0 (texActualR6StartupSentinelHomeLocalMaterial W 0)
  let doneOld:=texActualR6CoreModeMaterial 0 W 0 (texActualR6StartupSentinelHomeLocalMaterial W 1)
  let home:=texActualSelectedStartupHomeMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
  let low:=texActualSelectedStartupSlotLowMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
  texActualEpochSentinelTableMaterial core (texActualLaneGuideCallerCode gr) rawToken T
    (texActualR6PeekModeMaterial 0 W) (texActualR6PreparedModeMaterial 0 W) (texActualR6ZeroModeMaterial 0 W)
    (phaseSpliceOldMode extra producerOld) (phaseSpliceOldMode extra liveOld) (phaseSpliceOldMode extra doneOld) home low

/-- The same complete fixed physical program after the actual
original unit split. It depends only on the chosen finite
alphabet and K. The U/V readers, zero and returned indices,
launch and high-reader are the exact native original ones.
There is no per-epoch or per-source choice of control or table. -/
noncomputable def texActualSelectedCompleteFixedProgramChoiceMaterial {k g : Nat}
    (X : TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (kPos : 0<k) (K : Nat) :=
  let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
  let S:=texActualSelectedCompleteFixedSentinelChoiceMaterial X kPos K
  let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
  let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
  let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
  let A:=2*TexSelectedAllocatorFullA X.C.p a
  let gr:=texEpochRecordGuidePos X.C.hPositive
  let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide : 0<2) w)))
  let zeroMode:=texActualEpochSentinelOldModeMaterial pos.count close.count (texActualR6ZeroModeMaterial 0 W)
  let returned:=texActualEpochSentinelOldModeMaterial pos.count close.count (texActualR6ReturnedModeMaterial 0 W)
  let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB X.base))))) X.A.ha X.B.hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
  let baseCodec:=texPreparedBankCountCodec X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr raw
  let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec baseCodec X.C.hPositive)
  let V:=texNestedChildRecordView X.C.pPositive
      (⟨fun d l=>(X.C.E d l).1,fun d l=>(X.C.E d l).2⟩ : TexStationaryRecordView X.C.p k g)
  let read:=fun w j=>V.symbol (U.keepB w) j
  let put:=texActualSharedUnitPutMaterial X.C.pPositive X.B.hd X.B.hh X.B.hr gr X.C.E
  let unit:=texActualEpochFixedUnitBankMaterial (a:=A) X.blank read put
  let launch:=texActualEpochFixedUnitLaunchMaterial X.coldB
  texUnitSplitOriginalProgram S zeroMode returned launch high unit

end TwoTapes.Physical.Preparation
