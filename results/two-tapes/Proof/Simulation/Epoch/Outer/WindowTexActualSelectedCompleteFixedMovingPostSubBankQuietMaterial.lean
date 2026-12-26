module
public import WindowTexActualSelectedCompleteFixedMovingPostSubBankPaidMaterial
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual quiet Work prefixes and physical lease visits for the
same selected range13 descriptor and its real measured seed. -/
theorem texActualSelectedCompleteFixedMovingPostSubBankQuietMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat) (id:Fin 9)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (fixed:Fin 1) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB:Int→Prop):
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
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let post:=texActualR6ConcreteMovingPostBanksMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
    let bank:=texActualR6PostBankDescriptorMaterial (q:=0) W rfl post id
    let output:=fun i=>lift (texActualR6MovingPostSubRetagMaterial 0 W bank.off bank.room bank.exit i)
    let _returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let wrap (x:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    ∀ (c:Configuration bank.n A BSize) (paid:Nat),
      (∀ t<paid,bank.exit (run bank.bank c t).state=none) →
      (∀ t≤paid,ownsA (run bank.bank c t).headA ∧ ownsB (run bank.bank c t).headB) →
      let seed:=texActualMovingRetagCfgMaterial output c
      (∀ t≤paid,run S seed t=texActualMovingRetagCfgMaterial output (run bank.bank c t)) ∧
      (∀ t≤paid,Work t (wrap seed)=some (wrap (run S seed t),texTwoTapeOriginalQuietReports (run S seed) cursor ordinal 0 t)) ∧
      (∀ t≤paid,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB) ∧
      (∀ t<paid,(run S seed t).state≠zero) := by
  intro a b A BSize W pos close Q S lift zero post bank output returned P wrap Work c paid early visits seed
  have phys:=texActualSelectedCompleteFixedMovingPostSubBankPaidMaterial X hk K id c paid early
  let gr:=texEpochRecordGuidePos X.C.hPositive
  let high:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive
    (stationarySlotOld (by decide:0<2) w)))
  let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) X.A.ha X.B.hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
  let baseCodec:=texPreparedBankCountCodec X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr raw
  let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec baseCodec X.C.hPositive)
  let V:=texNestedChildRecordView X.C.pPositive
      (⟨fun d l=>(X.C.E d l).1,fun d l=>(X.C.E d l).2⟩ : TexStationaryRecordView X.C.p k g)
  let read:=fun w j=>V.symbol (U.keepB w) j
  let put:=texActualSharedUnitPutMaterial X.C.pPositive X.B.hd X.B.hh X.B.hr gr X.C.E
  let unit:=texActualEpochFixedUnitBankMaterial (a:=A) X.blank read put
  let launch:=texActualEpochFixedUnitLaunchMaterial X.coldB
  have quiet:=texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch high unit fixed seed
    source coins ordinal coin cursor paid latch phys.2
  refine ⟨phys.1,quiet,?_,phys.2⟩
  intro t ht
  rw [phys.1 t ht]
  exact visits t ht

end TwoTapes.Physical.Preparation
