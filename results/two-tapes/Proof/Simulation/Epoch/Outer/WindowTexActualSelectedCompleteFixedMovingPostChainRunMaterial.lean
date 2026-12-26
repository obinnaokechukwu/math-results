module
public import WindowTexActualSelectedCompleteFixedMovingPostSubBankPaidMaterial
public import WindowTexActualR6MovingPostPieceChainMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact measured post pieces composed in the actual once-chosen
decoded controller. Actual terminal retags are the only seams. -/
theorem texActualSelectedCompleteFixedMovingPostChainRunMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat):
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
    ∀ (ps:List (TexActualR6PostMeasuredPieceMaterial (q:=0) W rfl post))
      (c d:Configuration Q A BSize), TexActualR6PostPieceChainMaterial lift ps c d →
      run S c (texActualR6PostPieceSumMaterial ps)=d ∧
      ∀ t<texActualR6PostPieceSumMaterial ps,(run S c t).state≠zero := by
  intro a b A BSize W pos close Q S lift zero post ps c d chain
  have localRun (piece:TexActualR6PostMeasuredPieceMaterial (q:=0) W rfl post):
      run S (texActualR6PostPieceStartMaterial lift piece) piece.paid=texActualR6PostPieceEndMaterial lift piece ∧
      ∀ t<piece.paid,(run S (texActualR6PostPieceStartMaterial lift piece) t).state≠zero := by
    have actual:=texActualSelectedCompleteFixedMovingPostSubBankPaidMaterial X hk K piece.id piece.seed piece.paid piece.first
    exact ⟨actual.1 piece.paid le_rfl,actual.2⟩
  exact texActualR6PostPieceChainRunMaterial lift S zero localRun ps c d chain

end TwoTapes.Physical.Preparation
