module
public import WindowTexActualObservedPaidSegmentMaterial
public import WindowTexActualSelectedCompleteFixedMovingLastFlagFromReachedMaterial
public import WindowTexActualHeaderDigitObserverFactorsMaterial
public import WindowTexActualSelectedCompleteFixedMovingLastMountMaterial
public import WindowTexOriginalActualRetireSavedAndFlag

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The genuine true-last local flag writes one outer A bit and pays precisely one tick. The selected fixed S mounts that exact original bank without a saved retirement. -/
theorem texActualSelectedCompleteFixedMovingLastFlagObservedSegmentMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (fixed:Fin 1) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA:Int→Prop):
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
    let _zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let wrap (x:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) x fixed ordinal coin cursor latch
    let _Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    ∀ (reached:Configuration Q A BSize) (Aj:Int),
      reached.state=lift (texActualR6MovingLastEntryMaterial 0 W rfl) →
      reached.headA=Aj → ownsA Aj∧writesA Aj → ownsB reached.headB →
      TexActualObservedPaidSegmentMaterial S (originalPaperPreDriver P) source coins wrap
        (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive)
        (texActualHeaderDigitObserveMaterial X.B.hd X.B.hr (texEpochRecordGuidePos X.C.hPositive))
        (lift (texActualR6ReturnedModeMaterial 0 W)) ownsA ownsB reached 1
        (texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 1) := by
  intro a b A BSize W pos close Q S lift zero P wrap Work reached Aj mode atA grant park
  obtain ⟨_mode,_a,_b,echo,_bit,oldA,_offA,work,visits⟩:=
    texActualSelectedCompleteFixedMovingLastFlagFromReachedMaterial X hk K source coins fixed ordinal coin cursor latch ownsA ownsB writesA
      reached Aj mode atA grant park
  have proper:∀t<1,(run S reached t).state≠lift (texActualR6ReturnedModeMaterial 0 W):=by
    intro t ht eq
    have zero:t=0:=by omega
    subst t
    have core:=texActualEpochSentinelOldModeInjectiveMaterial (q:=0+texActualR6CoreExtraMaterial W) pos.count close.count (mode.symm.trans eq)
    unfold texActualR6MovingLastEntryMaterial at core
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial 0 W 13 (by decide) _).2.1 core
  refine ⟨work 1 le_rfl,(fun t ht=>⟨_,work t ht⟩),visits,proper,?_,?_⟩
  · intro t ht z
    rcases (show t=0∨t=1 by omega) with rfl|rfl
    · rfl
    · unfold texActualMovingStageNavReadMaterial
      rw [oldA z]
  · intro t ht z
    rcases (show t=0∨t=1 by omega) with rfl|rfl
    · rfl
    · exact congrArg (fun tape=>texActualHeaderDigitObserveMaterial X.B.hd X.B.hr (texEpochRecordGuidePos X.C.hPositive) (tape z)) echo

end TwoTapes.Physical.Preparation
