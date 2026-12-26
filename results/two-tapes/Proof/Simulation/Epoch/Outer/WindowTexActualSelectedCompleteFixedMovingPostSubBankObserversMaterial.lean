module
public import WindowTexActualSelectedCompleteFixedMovingPostSubBankPaidMaterial
public import WindowTexActualMovingEndingDescriptorRowsMaterial
public import WindowTexActualSelectedCompleteFixedMovingPostPieceProperMaterial
public import WindowTexActualR6PostBankDescriptorMaterial
public import WindowTexActualR6MountedMovingPostSubBankMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Mount a genuinely measured descriptor of the nine actual moving
post banks on the one selected finite-alphabet program. Every paid
prefix preserves raw physical tapes and heads, with only the
already-literal producing terminal retag; no additional tick. -/
theorem texActualSelectedCompleteFixedMovingPostSubBankObserversMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat) (id:Fin 9)(nonzero:id≠0):
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let b:=UnitRulerB X.base
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let BSize:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let _Q:=0+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial pos.count close.count+1
    let S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let post:=texActualR6ConcreteMovingPostBanksMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
    let bank:=texActualR6PostBankDescriptorMaterial (q:=0) W rfl post id
    let output:=fun i=>lift (texActualR6MovingPostSubRetagMaterial 0 W bank.off bank.room bank.exit i)
    ∀ (c:Configuration bank.n A BSize) (paid:Nat),
      (∀ t<paid,bank.exit (run bank.bank c t).state=none) →
      let seed:=texActualMovingRetagCfgMaterial output c
      let Aobs:=texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      let Bobs:=texActualHeaderDigitObserveMaterial X.B.hd X.B.hr (texEpochRecordGuidePos X.C.hPositive)
      (∀ t<paid,(run S seed t).state≠returned) ∧
      ∀ t≤paid,(∀ z,Aobs ((run S seed t).tapeA z)=Aobs (seed.tapeA z))∧
        (∀ z,Bobs ((run S seed t).tapeB z)=Bobs (seed.tapeB z)) := by
  intro a b A BSize W pos close Q S lift returned post bank output c paid early seed Aobs Bobs
  have actual:=texActualSelectedCompleteFixedMovingPostSubBankPaidMaterial X hk K id c paid early
  have proper:=texActualSelectedCompleteFixedMovingPostPieceProperMaterial X hk K id c paid early
  have rows:TexActualEndingPostRowCustodyMaterial bank.bank Aobs Bobs:=
    texActualMovingEndingDescriptorRowsMaterial (q:=0) hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E W rfl id nonzero
  refine ⟨proper,?_⟩
  intro t ht
  have replay:run S seed t=texActualMovingRetagCfgMaterial output (run bank.bank c t):=actual.1 t ht
  rw [replay]
  exact ⟨texActualARowObserverRunMaterial bank.bank Aobs rows.1 c t,
    texActualBRowObserverRunMaterial bank.bank Bobs rows.2 c t⟩

end TwoTapes.Physical.Preparation
