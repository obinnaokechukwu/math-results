module
public import WindowTexActualSelectedCompleteFixedMovingPostSubBankQuietMaterial
public import WindowTexOriginalActualRetireSavedAndFlag
public import WindowTexActualR6MovingPostExitNoneMaterial
public import WindowTexActualSelectedCompleteFixedMovingFailedFlagReplayMaterial
public import WindowTexActualMovingFailedFlagRawFromReplayMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual failed detector has physically reached the failed flag
entry. Retire its genuine saved marker and author flag one, mounting
those precise paid rows on the one selected S/P. The countdown inlet
and raw physical observations come from that exact attained run. -/
theorem texActualSelectedCompleteFixedMovingFailedFlagFromReachedMaterial {k g:Nat}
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
      final.state=lift (texActualR6MovingPostCountdownEntryMaterial 0 W rfl) ∧ final.headA=Aj ∧ final.headB=W0+Int.ofNat (7*m+1) ∧
      texEpochRecordLeftRead X.C.hPositive (final.tapeB (W0+Int.ofNat (7*m+1)))=false ∧
      stationarySlotPayload (by decide:0<2) (final.tapeA Aj)=1 ∧
      (∀ z,stationarySlotOld (by decide:0<2) (final.tapeA z)=stationarySlotOld (by decide:0<2) (reached.tapeA z)) ∧
      (∀ z,z≠Aj→final.tapeA z=reached.tapeA z) ∧
      (∀ z,z≠W0+Int.ofNat (7*m+1)→final.tapeB z=reached.tapeB z) ∧
      (∀ z,∀ l,texEpochLaneGuideRead X.C.D X.C.hPositive (final.tapeB z) l=texEpochLaneGuideRead X.C.D X.C.hPositive (reached.tapeB z) l) ∧
      (∀ z,stationarySlotOld (texEpochRecordGuidePos X.C.hPositive) (final.tapeB z)=stationarySlotOld (texEpochRecordGuidePos X.C.hPositive) (reached.tapeB z)) ∧
      (∀ t≤paid,Work t (wrap reached)=some (wrap (run S reached t),texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 t)) ∧
      (∀ t≤paid,ownsA (run S reached t).headA ∧ ownsB (run S reached t).headB) := by
  intro a b A BSize W pos close Q S lift zero post P wrap Work reached Aj W0 m mp reachedMode atA atWall chart grantA lease grantB paid final
  have actual:=texActualSelectedCompleteFixedMovingFailedFlagReplayMaterial X hk K source coins fixed ordinal coin cursor latch ownsA ownsB writesA writesB
    reached Aj W0 m mp reachedMode atA atWall chart grantA lease grantB
  let c:=phaseSpliceView (0:Fin 2) reached
  let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)
  let bank:=texActualR6PostBankDescriptorMaterial (q:=0) W rfl post (1:Fin 9)
  let output:=fun i=>lift (texActualR6MovingPostSubRetagMaterial 0 W bank.off bank.room bank.exit i)
  have endpoint:final=texActualMovingRetagCfgMaterial output (run bank.bank seed paid):=actual.1 paid le_rfl
  obtain ⟨atAF,atBF,clear,bit,oldA,offA,offB,guideB,oldB⟩:=
    texActualMovingFailedFlagRawFromReplayMaterial X.C.D X.C.hPositive reached final output Aj W0 m mp
      atA atWall chart ownsA ownsB writesA writesB grantA lease grantB endpoint
  exact ⟨actual.2.1,atAF,atBF,clear,bit,oldA,offA,offB,guideB,oldB,actual.2.2.1,actual.2.2.2⟩

end TwoTapes.Physical.Preparation
