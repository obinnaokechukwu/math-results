module
public import WindowTexActualSelectedCompleteFixedMovingPostSubBankQuietMaterial
public import WindowTexActualR6MovingPostSeamModesMaterial
public import WindowTexActualR6MovingPostExitNoneMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual selected last bank mounts the independently measured literal local run.
The exact physical firstness/terminal/visits come from that same run; no extra tick. -/
theorem texActualSelectedCompleteFixedMovingLastMountMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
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
    let bank:=texActualR6PostBankDescriptorMaterial (q:=0) W rfl post (2:Fin 9)
    let output:=fun i=>lift (texActualR6MovingPostSubRetagMaterial 0 W bank.off bank.room bank.exit i)
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let wrap (x:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    ∀ (reached:Configuration Q A BSize) (paid:Nat),
      reached.state=lift (texActualR6MovingLastEntryMaterial 0 W rfl) →
      let c:=phaseSpliceView (0:Fin 2) reached
      let seed:=c
      let localEnd:=run bank.bank seed paid
      (∀ t<paid,(run bank.bank seed t).state≠(1:Fin 2)) →
      localEnd.state=(1:Fin 2) →
      (∀ t≤paid,ownsA (run bank.bank seed t).headA ∧ ownsB (run bank.bank seed t).headB) →
      (∀ t≤paid,run S reached t=texActualMovingRetagCfgMaterial output (run bank.bank seed t)) ∧
      (run S reached paid).state=lift (texActualR6MovingPostCountdownEntryMaterial 0 W rfl) ∧
      (∀ t≤paid,Work t (wrap reached)=some (wrap (run S reached t),texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 t)) ∧
      (∀ t≤paid,ownsA (run S reached t).headA ∧ ownsB (run S reached t).headB) ∧
      (∀ t<paid,(run S reached t).state≠zero) := by
  intro a b A BSize W pos close Q S lift zero post bank output P wrap Work reached paid reachedMode c seed localEnd first stop visits
  have early:∀ t<paid,bank.exit (run bank.bank seed t).state=none:=by
    intro t ht
    exact (texActualR6MovingPostExitNoneMaterial (q:=0) W rfl post (2:Fin 9) _).2
      (fun hit=>first t ht (Fin.ext hit))
  let retagged:=texActualMovingRetagCfgMaterial output seed
  have seam:retagged=reached:=by
    change (⟨lift (texActualR6MovingLastEntryMaterial 0 W rfl),reached.tapeA,reached.tapeB,reached.headA,reached.headB⟩:Configuration Q A BSize)=reached
    rw [←reachedMode]
  have actual:=texActualSelectedCompleteFixedMovingPostSubBankQuietMaterial X hk K (2:Fin 9) source coins fixed ordinal coin cursor latch ownsA ownsB seed paid early visits
  change (∀ t≤paid,run S retagged t=texActualMovingRetagCfgMaterial output (run bank.bank seed t)) ∧
      (∀ t≤paid,Work t (wrap retagged)=some (wrap (run S retagged t),texTwoTapeOriginalQuietReports (run S retagged) cursor ordinal 0 t)) ∧
      (∀ t≤paid,ownsA (run S retagged t).headA ∧ ownsB (run S retagged t).headB) ∧
      (∀ t<paid,(run S retagged t).state≠zero) at actual
  rw [seam] at actual
  refine ⟨actual.1,?_,actual.2.1,actual.2.2.1,actual.2.2.2⟩
  rw [actual.1 paid le_rfl]
  change output localEnd.state=_
  rw [stop]
  have width:W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k:=rfl
  have exitNow:bank.exit (1:Fin 2)=some (texActualR6MovingPostCountdownEntryMaterial 0 W width):=by
    change (if (1:Fin 2)=1 then some (texActualR6MovingPostCountdownEntryMaterial 0 W width) else none)=_
    exact ite_eq_left rfl
  change lift (texActualR6MovingPostSubRetagMaterial 0 W bank.off bank.room bank.exit (1:Fin 2))=
    lift (texActualR6MovingPostCountdownEntryMaterial 0 W width)
  unfold texActualR6MovingPostSubRetagMaterial
  exact congrArg (fun v=>lift (match v with
    | some hit=>hit
    | none=>texActualR6MovingPostSubModeMaterial 0 W bank.off bank.room (1:Fin 2))) exitNow

end TwoTapes.Physical.Preparation
