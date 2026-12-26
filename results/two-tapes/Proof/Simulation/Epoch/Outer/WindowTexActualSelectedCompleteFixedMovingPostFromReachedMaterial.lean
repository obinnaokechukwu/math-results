module
public import WindowTexActualSelectedCompleteFixedMovingPostChainRunMaterial
public import WindowTexActualR6MovingPostCompleteLocalChronologyMaterial
public import WindowTexActualR6MovingPostCountdownReachedSeamMaterial
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The real reached countdown follows the measured failed/last flag.
The four local banks and actual decision-selected home produce the
exact physical failed-scan entry or returned endpoint on the same
selected decoded S/P. No stand-alone future configuration is supplied. -/
theorem texActualSelectedCompleteFixedMovingPostFromReachedMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (fixed:Fin 1) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB:Int→Prop) :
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
    let _returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let wrap (x:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    ∀ (reached:Configuration Q A BSize)
      (rPaid wPaid bPaid dPaid fPaid hPaid:Nat) (A1 ALo Bp:Int) (j counterBits:Nat),
      reached.state=lift (texActualR6MovingPostCountdownEntryMaterial 0 W rfl) →
      let base:=phaseSpliceView (0:Fin 2) reached
      TexActualR6PostFourMeasuredMaterial post base rPaid wPaid bPaid dPaid →
      let reset:=run post.countdown (texActualPostResetSeedMaterial base) rPaid
      let wall:=run post.wall (texActualPostWallSeedMaterial reset) wPaid
      let written:=run post.writeback (texActualPostWritebackSeedMaterial k wall) bPaid
      let decided:=run post.decision (texActualPostDecisionSeedMaterial (k:=k) written) dPaid
      ((decided.state=(15:Fin 20) ∧ j+1≠2^counterBits ∧
        ReadOnlyBankRun post.failedReanchor (phaseSpliceOldCfg 4 (phaseSpliceView (0:Fin 2) decided)) fPaid
          (5:Fin 6) A1 ALo ownsA ownsB) ∨
      (decided.state=(19:Fin 20) ∧ j+1=2^counterBits ∧
        ReadOnlyBankRun post.lastHome (phaseSpliceView (0:Fin 2) decided) hPaid
          (1:Fin 2) A1 Bp ownsA ownsB)) →
      let last:=j+1=2^counterBits
      let paid:=rPaid+wPaid+bPaid+dPaid+(if last then hPaid else fPaid)
      let finish:Configuration Q A BSize:=
        if last then ⟨lift (texActualR6ReturnedModeMaterial 0 W),decided.tapeA,decided.tapeB,A1,Bp⟩
        else ⟨lift (texActualR6MovingFailedClearModeMaterial 0 W),decided.tapeA,decided.tapeB,A1,ALo⟩
      run S reached paid=finish ∧
      (∀ t≤paid,Work t (wrap reached)=some (wrap (run S reached t),texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 t)) ∧
      ∀ t<paid,(run S reached t).state≠zero := by
  intro a b A BSize W pos close Q S lift zero post returned P wrap Work reached rPaid wPaid bPaid dPaid fPaid hPaid A1 ALo Bp j counterBits
    reachedMode base measured reset wall written decided homes last paid finish
  let seed:=texActualMovingRetagCfgMaterial (fun i:Fin 17=>lift (texActualR6PostOutputModeMaterial W rfl post 3 i))
    (texActualPostResetSeedMaterial base)
  have seam:seed=reached:=texActualR6CountdownStartOfReachedMaterial W rfl post lift reached reachedMode
  have chronology:=texActualR6PostCompleteLocalChronologyMaterial W rfl post lift base rPaid wPaid bPaid dPaid fPaid hPaid
    A1 ALo Bp j counterBits ownsA ownsB measured homes
  have phys:run S seed paid=finish ∧ ∀ t<paid,(run S seed t).state≠zero := by
    rcases chronology with ⟨ordinary,ps,_,bill,chain⟩|⟨lastNow,ps,_,bill,chain⟩
    · have actual:=texActualSelectedCompleteFixedMovingPostChainRunMaterial X hk K ps _ _ chain
      have billEq:paid=texActualR6PostPieceSumMaterial ps:=by
        change rPaid+wPaid+bPaid+dPaid+(if j+1=2^counterBits then hPaid else fPaid)=_
        rw [ite_eq_right ordinary,bill]
      have finalEq:finish=⟨lift (texActualR6MovingFailedClearModeMaterial 0 W),decided.tapeA,decided.tapeB,A1,ALo⟩:=by
        change (if j+1=2^counterBits then _ else _)=_
        rw [ite_eq_right ordinary]
      rw [billEq,finalEq]
      exact actual
    · have actual:=texActualSelectedCompleteFixedMovingPostChainRunMaterial X hk K ps _ _ chain
      have billEq:paid=texActualR6PostPieceSumMaterial ps:=by
        change rPaid+wPaid+bPaid+dPaid+(if j+1=2^counterBits then hPaid else fPaid)=_
        rw [ite_eq_left lastNow,bill]
      have finalEq:finish=⟨lift (texActualR6ReturnedModeMaterial 0 W),decided.tapeA,decided.tapeB,A1,Bp⟩:=by
        change (if j+1=2^counterBits then _ else _)=_
        rw [ite_eq_left lastNow]
      rw [billEq,finalEq]
      exact actual
  rw [seam] at phys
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
  have quiet:=texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch high unit fixed reached
    source coins ordinal coin cursor paid latch phys.2
  exact ⟨phys.1,quiet,phys.2⟩

end TwoTapes.Physical.Preparation
