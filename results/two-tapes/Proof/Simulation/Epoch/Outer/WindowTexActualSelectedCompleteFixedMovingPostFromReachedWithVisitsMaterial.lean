module
public import WindowTexActualSelectedCompleteFixedMovingPostFromReachedMaterial
public import WindowTexActualSelectedCompleteFixedMovingPostChainRunMaterial
public import WindowTexActualR6MovingPostCompleteLocalChronologyMaterial
public import WindowTexActualR6MovingPostPieceVisitsMaterial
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
theorem texActualSelectedCompleteFixedMovingPostFromReachedWithVisitsMaterial {k g:Nat}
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
      (∀ t≤rPaid,ownsA (run post.countdown (texActualPostResetSeedMaterial base) t).headA∧ownsB (run post.countdown (texActualPostResetSeedMaterial base) t).headB) →
      (∀ t≤wPaid,ownsA (run post.wall (texActualPostWallSeedMaterial reset) t).headA∧ownsB (run post.wall (texActualPostWallSeedMaterial reset) t).headB) →
      (∀ t≤bPaid,ownsA (run post.writeback (texActualPostWritebackSeedMaterial k wall) t).headA∧ownsB (run post.writeback (texActualPostWritebackSeedMaterial k wall) t).headB) →
      (∀ t≤dPaid,ownsA (run post.decision (texActualPostDecisionSeedMaterial (k:=k) written) t).headA∧ownsB (run post.decision (texActualPostDecisionSeedMaterial (k:=k) written) t).headB) →
      let last:=j+1=2^counterBits
      let paid:=rPaid+wPaid+bPaid+dPaid+(if last then hPaid else fPaid)
      let finish:Configuration Q A BSize:=
        if last then ⟨lift (texActualR6ReturnedModeMaterial 0 W),decided.tapeA,decided.tapeB,A1,Bp⟩
        else ⟨lift (texActualR6MovingFailedClearModeMaterial 0 W),decided.tapeA,decided.tapeB,A1,ALo⟩
      run S reached paid=finish ∧
      (∀ t≤paid,Work t (wrap reached)=some (wrap (run S reached t),texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 t)) ∧
      (∀ t<paid,(run S reached t).state≠zero) ∧
      ∀ t≤paid,ownsA (run S reached t).headA∧ownsB (run S reached t).headB := by
  intro a b A BSize W pos close Q S lift zero post returned P wrap Work reached rPaid wPaid bPaid dPaid fPaid hPaid A1 ALo Bp j counterBits
    reachedMode base measured reset wall written decided homes rVisits wVisits bVisits dVisits last paid finish
  have mounted:=texActualSelectedCompleteFixedMovingPostFromReachedMaterial X hk K source coins fixed ordinal coin cursor latch ownsA ownsB reached
    rPaid wPaid bPaid dPaid fPaid hPaid A1 ALo Bp j counterBits reachedMode measured homes
  let seed:=texActualMovingRetagCfgMaterial (fun i:Fin 17=>lift (texActualR6PostOutputModeMaterial W rfl post 3 i))
    (texActualPostResetSeedMaterial base)
  have seam:seed=reached:=texActualR6CountdownStartOfReachedMaterial W rfl post lift reached reachedMode
  obtain ⟨ps,_,bill,visits,front⟩:=
    texActualR6PostFourPieceChainWithVisitsMaterial W rfl post lift base rPaid wPaid bPaid dPaid measured ownsA ownsB rVisits wVisits bVisits dVisits
  have localRun (piece:TexActualR6PostMeasuredPieceMaterial (q:=0) W rfl post):
      run S (texActualR6PostPieceStartMaterial lift piece) piece.paid=texActualR6PostPieceEndMaterial lift piece ∧
      ∀ t<piece.paid,(run S (texActualR6PostPieceStartMaterial lift piece) t).state≠zero :=by
    have actual:=texActualSelectedCompleteFixedMovingPostSubBankPaidMaterial X hk K piece.id piece.seed piece.paid piece.first
    exact ⟨actual.1 piece.paid le_rfl,actual.2⟩
  have localVisits (piece:TexActualR6PostMeasuredPieceMaterial (q:=0) W rfl post)
      (vis:TexActualR6PostPieceVisitsMaterial ownsA ownsB piece):
      ∀ t≤piece.paid,ownsA (run S (texActualR6PostPieceStartMaterial lift piece) t).headA∧
        ownsB (run S (texActualR6PostPieceStartMaterial lift piece) t).headB :=by
    intro t ht
    have actual:=texActualSelectedCompleteFixedMovingPostSubBankPaidMaterial X hk K piece.id piece.seed piece.paid piece.first
    let bank:=texActualR6PostBankDescriptorMaterial (q:=0) W rfl post piece.id
    let output:=fun i=>lift (texActualR6MovingPostSubRetagMaterial 0 W bank.off bank.room bank.exit i)
    have replay:run S (texActualR6PostPieceStartMaterial lift piece) t=
        texActualMovingRetagCfgMaterial output (run bank.bank piece.seed t):=actual.1 t ht
    rw [replay]
    exact vis t ht
  have entry:ownsA seed.headA∧ownsB seed.headB:=rVisits 0 (Nat.zero_le _)
  have output:∀ t≤paid,ownsA (run S seed t).headA∧ownsB (run S seed t).headB :=by
    rcases homes with ⟨state,ordinary,home⟩|⟨state,lastNow,home⟩
    · obtain ⟨qs,_,qbill,qvis,qchain⟩:=texActualR6PostAppendFailedReanchorWithVisitsMaterial W rfl post lift ps seed decided front
        state fPaid A1 ALo ownsA ownsB visits home
      have all:=texActualR6PostPieceChainRunWithVisitsMaterial lift S zero localRun ownsA ownsB localVisits qs _ _ qchain qvis entry
      have clock:texActualR6PostPieceSumMaterial qs=paid:=by
        change _=rPaid+wPaid+bPaid+dPaid+(if j+1=2^counterBits then hPaid else fPaid)
        rw [qbill,bill,ite_eq_right ordinary]
      rw [clock] at all
      exact all.2.2
    · obtain ⟨qs,_,qbill,qvis,qchain⟩:=texActualR6PostAppendLastHomeWithVisitsMaterial W rfl post lift ps seed decided front
        state hPaid A1 Bp ownsA ownsB visits home
      have all:=texActualR6PostPieceChainRunWithVisitsMaterial lift S zero localRun ownsA ownsB localVisits qs _ _ qchain qvis entry
      have clock:texActualR6PostPieceSumMaterial qs=paid:=by
        change _=rPaid+wPaid+bPaid+dPaid+(if j+1=2^counterBits then hPaid else fPaid)
        rw [qbill,bill,ite_eq_left lastNow]
      rw [clock] at all
      exact all.2.2
  rw [seam] at output
  exact ⟨mounted.1,mounted.2.1,mounted.2.2,output⟩

end TwoTapes.Physical.Preparation
