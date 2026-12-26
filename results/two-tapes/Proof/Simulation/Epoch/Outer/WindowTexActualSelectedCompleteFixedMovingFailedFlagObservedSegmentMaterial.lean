module
public import WindowTexActualSelectedCompleteFixedMovingFailedFlagReplayMaterial
public import WindowTexActualSelectedCompleteFixedMovingPostSubBankObserversMaterial
public import WindowTexOriginalActualRetireSavedAndFlag
public import WindowTexActualR6MovingPostExitNoneMaterial
public import WindowTexActualR6MountedFailedFitRetirePaidKernelMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualObservedPaidSegmentMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual failed detector has physically reached the failed flag
entry. Retire its genuine saved marker and author flag one, mounting
those precise paid rows on the one selected S/P. The countdown inlet
and raw physical observations come from that exact attained run. -/
theorem texActualSelectedCompleteFixedMovingFailedFlagReplayWithObserversMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (fixed:Fin 1) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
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
    let S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let _zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let _post:=texActualR6ConcreteMovingPostBanksMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let wrap (x:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    ∀ (reached:Configuration Q A BSize) (Aj W0:Int) (m:Nat),0<m →
      reached.state=lift (texActualR6MovingFailEntryMaterial 0 W rfl) →
      reached.headA=Aj → reached.headB=W0+Int.ofNat (6*m) →
      (∀ i≤m+1,texEpochRecordLeftRead X.C.hPositive (reached.tapeB (reached.headB+Int.ofNat i))=decide (i=m+1)) →
      ownsA Aj∧writesA Aj →
      (∀ i≤m+1,ownsB (reached.headB+Int.ofNat i)) →
      writesB (W0+Int.ofNat (7*m+1)) →
      let paid:=m+4
      let final:=run S reached paid
      let c:=phaseSpliceView (0:Fin 2) reached
      let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)
      let bank:=texActualR6PostBankDescriptorMaterial (q:=0) W rfl _post (1:Fin 9)
      let output:=fun i=>lift (texActualR6MovingPostSubRetagMaterial 0 W bank.off bank.room bank.exit i)
      (∀ t≤paid,run S reached t=texActualMovingRetagCfgMaterial output (run bank.bank seed t)) ∧
      final.state=lift (texActualR6MovingPostCountdownEntryMaterial 0 W rfl) ∧
      (∀ t≤paid,Work t (wrap reached)=some (wrap (run S reached t),texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 t)) ∧
      (∀ t≤paid,ownsA (run S reached t).headA ∧ ownsB (run S reached t).headB) ∧
      (∀ t<paid,(run S reached t).state≠lift (texActualR6ReturnedModeMaterial 0 W)) ∧
      ∀ t≤paid,
        (∀ z,texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive ((run S reached t).tapeA z)=
          texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive (reached.tapeA z)) ∧
        (∀ z,texActualHeaderDigitObserveMaterial X.B.hd X.B.hr (texEpochRecordGuidePos X.C.hPositive) ((run S reached t).tapeB z)=
          texActualHeaderDigitObserveMaterial X.B.hd X.B.hr (texEpochRecordGuidePos X.C.hPositive) (reached.tapeB z)) := by
  intro a b A BSize W pos close Q S lift zero post P wrap Work reached Aj W0 m mp reachedMode atA atWall chart grantA lease grantB paid final c seed bank output
  let retagged:=texActualMovingRetagCfgMaterial output seed
  let localEnd:=run bank.bank seed paid
  have localActual:=texOriginalActualRetireSavedAndFlag X.C.D X.C.hPositive false c rfl Aj W0 m mp atA atWall chart
    ownsA ownsB writesA writesB grantA lease grantB
  obtain ⟨measured,stop,_,_,_,_,_,_,_,_,_⟩:=localActual
  have actualMeasured:TexOriginalMeasuredWriteBank bank.bank seed paid localEnd ownsA ownsB:=measured
  have stopNow:localEnd.state=(5:Fin 6):=stop
  have early:∀ t<paid,bank.exit (run bank.bank seed t).state=none:=by
    intro t ht
    have no: (run bank.bank seed t).state≠(5:Fin 6):=by
      intro hit
      exact actualMeasured.first t ht (hit.trans stopNow.symm)
    apply (texActualR6MovingPostExitNoneMaterial (q:=0) W rfl post (1:Fin 9) (run bank.bank seed t).state).2
    intro hit
    exact no (Fin.ext hit)
  have actual:=texActualSelectedCompleteFixedMovingPostSubBankQuietMaterial X hk K (1:Fin 9) source coins fixed ordinal coin cursor latch ownsA ownsB seed paid early actualMeasured.visits
  have seam:retagged=reached:=by
    change (⟨lift (texActualR6MovingFailEntryMaterial 0 W rfl),reached.tapeA,reached.tapeB,reached.headA,reached.headB⟩:Configuration Q A BSize)=reached
    rw [←reachedMode]
  change (∀ t≤paid,run S retagged t=texActualMovingRetagCfgMaterial output (run bank.bank seed t)) ∧
      (∀ t≤paid,Work t (wrap retagged)=some (wrap (run S retagged t),texTwoTapeOriginalQuietReports (run S retagged) cursor ordinal 0 t)) ∧
      (∀ t≤paid,ownsA (run S retagged t).headA ∧ ownsB (run S retagged t).headB) ∧ _ at actual
  rw [seam] at actual
  have endpoint:final=texActualMovingRetagCfgMaterial output localEnd:=actual.1 paid le_rfl
  have finalMode:final.state=lift (texActualR6MovingPostCountdownEntryMaterial 0 W rfl):=by
    rw [endpoint]
    change output localEnd.state=_
    rw [stopNow]
    rfl
  have full:=texActualSelectedCompleteFixedMovingPostSubBankObserversMaterial X hk K (1:Fin 9) (by decide) seed paid early
  change (∀ t<paid,(run S retagged t).state≠lift (texActualR6ReturnedModeMaterial 0 W)) ∧
      ∀ t≤paid,
        (∀ z,texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive ((run S retagged t).tapeA z)=
          texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive (retagged.tapeA z)) ∧
        (∀ z,texActualHeaderDigitObserveMaterial X.B.hd X.B.hr (texEpochRecordGuidePos X.C.hPositive) ((run S retagged t).tapeB z)=
          texActualHeaderDigitObserveMaterial X.B.hd X.B.hr (texEpochRecordGuidePos X.C.hPositive) (retagged.tapeB z)) at full
  rw [seam] at full
  exact ⟨actual.1,finalMode,actual.2.1,actual.2.2.1,full.1,full.2⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual failed detector has physically reached the failed flag
entry. Retire its genuine saved marker and author flag one, mounting
those precise paid rows on the one selected S/P. The countdown inlet
and raw physical observations come from that exact attained run. -/
theorem texActualSelectedCompleteFixedMovingFailedFlagObservedSegmentMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (fixed:Fin 1) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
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
    let S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let _zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let _post:=texActualR6ConcreteMovingPostBanksMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let wrap (x:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) x fixed ordinal coin cursor latch
    let _Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    ∀ (reached:Configuration Q A BSize) (Aj W0:Int) (m:Nat),0<m →
      reached.state=lift (texActualR6MovingFailEntryMaterial 0 W rfl) →
      reached.headA=Aj → reached.headB=W0+Int.ofNat (6*m) →
      (∀ i≤m+1,texEpochRecordLeftRead X.C.hPositive (reached.tapeB (reached.headB+Int.ofNat i))=decide (i=m+1)) →
      ownsA Aj∧writesA Aj →
      (∀ i≤m+1,ownsB (reached.headB+Int.ofNat i)) →
      writesB (W0+Int.ofNat (7*m+1)) →
      let paid:=m+4
      TexActualObservedPaidSegmentMaterial S (originalPaperPreDriver P) source coins wrap
        (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive)
        (texActualHeaderDigitObserveMaterial X.B.hd X.B.hr (texEpochRecordGuidePos X.C.hPositive))
        (lift (texActualR6ReturnedModeMaterial 0 W)) ownsA ownsB reached paid
        (texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 paid) := by
  intro a b A BSize W pos close Q S lift zero post P wrap Work reached Aj W0 m mp reachedMode atA atWall chart grantA lease grantB paid
  obtain ⟨_replay,_mode,work,visits,proper,fields⟩:=
    texActualSelectedCompleteFixedMovingFailedFlagReplayWithObserversMaterial X hk K source coins fixed ordinal coin cursor latch ownsA ownsB writesA writesB
      reached Aj W0 m mp reachedMode atA atWall chart grantA lease grantB
  exact ⟨work paid le_rfl,(fun t ht=>⟨_,work t ht⟩),visits,proper,(fun t ht=>(fields t ht).1),(fun t ht=>(fields t ht).2)⟩

end TwoTapes.Physical.Preparation
