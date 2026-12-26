module
public import WindowTexActualSelectedCompleteFixedMovingLastMountMaterial
public import WindowTexOriginalActualRetireSavedAndFlag

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The genuine true-last local flag writes one outer A bit and pays precisely one tick. The selected fixed S mounts that exact original bank without a saved retirement. -/
theorem texActualSelectedCompleteFixedMovingLastFlagFromReachedMaterial {k g:Nat}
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
    let post:=texActualR6ConcreteMovingPostBanksMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
    let bank:=texActualR6PostBankDescriptorMaterial (q:=0) W rfl post (2:Fin 9)
    let _output:=fun i=>lift (texActualR6MovingPostSubRetagMaterial 0 W bank.off bank.room bank.exit i)
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let wrap (x:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    ∀ (reached:Configuration Q A BSize) (Aj:Int),
      reached.state=lift (texActualR6MovingLastEntryMaterial 0 W rfl) →
      reached.headA=Aj → ownsA Aj∧writesA Aj → ownsB reached.headB →
      let final:=run S reached 1
      final.state=lift (texActualR6MovingPostCountdownEntryMaterial 0 W rfl) ∧ final.headA=Aj ∧ final.headB=reached.headB ∧
      final.tapeB=reached.tapeB ∧ stationarySlotPayload (by decide:0<2) (final.tapeA Aj)=1 ∧
      (∀ z,stationarySlotOld (by decide:0<2) (final.tapeA z)=stationarySlotOld (by decide:0<2) (reached.tapeA z)) ∧
      (∀ z,z≠Aj→final.tapeA z=reached.tapeA z) ∧
      (∀ t≤1,Work t (wrap reached)=some (wrap (run S reached t),texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 t)) ∧
      (∀ t≤1,ownsA (run S reached t).headA∧ownsB (run S reached t).headB) := by
  intro a b A BSize W pos close Q S lift zero post bank output P wrap Work reached Aj mode atA grant park final
  let c:=phaseSpliceView (0:Fin 2) reached
  let localEnd:=run (texOriginalActualPostShiftFlagTable false) c 1
  obtain ⟨measured,stop,headA,headB,echo,flag,oldA,offA⟩:=
    texOriginalActualPostShiftFlagPaid false c rfl Aj atA ownsA ownsB writesA grant park
  have localMeasured:TexOriginalMeasuredWriteBank bank.bank c 1 (run bank.bank c 1) ownsA ownsB:=measured
  have stopNow:(run bank.bank c 1).state=(1:Fin 2):=stop
  have first:∀ t<1,(run bank.bank c t).state≠(1:Fin 2):=by
    intro t ht hit
    exact localMeasured.first t ht (hit.trans stopNow.symm)
  have actual:=texActualSelectedCompleteFixedMovingLastMountMaterial X hk K source coins fixed ordinal coin cursor latch ownsA ownsB reached 1 mode
    first stopNow localMeasured.visits
  have endpoint:final=texActualMovingRetagCfgMaterial output localEnd:=actual.1 1 (by decide)
  refine ⟨actual.2.1,?_,?_,?_,?_,?_,?_,actual.2.2.1,actual.2.2.2.1⟩
  · rw [endpoint]; exact headA
  · rw [endpoint]; exact headB
  · rw [endpoint]; exact echo
  · rw [endpoint]; exact flag
  · intro z; rw [endpoint]; exact oldA z
  · intro z ne; rw [endpoint]; exact offA z ne

end TwoTapes.Physical.Preparation
