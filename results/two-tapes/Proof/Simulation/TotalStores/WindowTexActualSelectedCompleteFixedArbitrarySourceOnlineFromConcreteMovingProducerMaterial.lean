module
public import WindowTexActualSelectedCompleteFixedPositiveLocalEpochFromConcreteMovingProducerMaterial
public import WindowTexActualSelectedCompleteFixedArbitrarySourceOnlineFromPositiveLocalMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualSelectedCompleteFixedArbitrarySourceOnlineFromConcreteMovingProducerMaterial {k g : Nat}
    (X : TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (kPos : 0<k)
    (K startupConstant : Nat) (room : 8≤K) (startupRoom:4*(k+10)+2*K+115≤startupConstant)
    (positive : ∀ (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))),
      (∀ i,∃ cmd,source i=some cmd) → ∀ (coins : CoinTable) (epoch : Nat),0<epoch→
      TexActualSelectedCompleteFixedConcreteMovingProducerEpochMaterial X kPos K startupConstant epoch room 0 source coins):
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let q:=0+texActualR6CoreExtraMaterial W
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let B:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p (UnitRulerB X.base)
    let T:=texActualSelectedCompleteFixedEpochBanksChoiceMaterial X
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let extra:=texActualEpochGlobalExtraMaterial pos.count close.count
    let Q:=TexUnitSplitControl (q+extra+1) (10*B^5+1) 1 k g
    let P:=texActualSelectedCompleteFixedProgramChoiceMaterial X kPos K
    let DO:=texActualEpochNamedBankMaterial q T 0
    let mode:=Fin.castSucc (texActualEpochStaticBankModeMaterial DO (0:Fin 12))
    let inputA:=texActualEpochRootProductOrdinaryInputWordMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.C.EP X.C.EG X.coldA X.blank
    let arena:=texActualOuterEpochArenaRadiusMaterial k K
    Nonempty (OriginalPaperPreDriverPhase Q≃Fin
      (texActualFixedSplitControlWidthMaterial (q+extra+1) (10*B^5+1) 1 k g+
        texActualFixedSplitControlWidthMaterial (q+extra+1) (10*B^5+1) 1 k g)) ∧
    Nonempty (TexTwoTapeOriginalWord A B≃Fin (A+B)) ∧
    (∀ st xs,P.asks st xs=false) ∧
    (∀ (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins other : CoinTable)
      (paid : Nat) (start : TrailingState 2 (OriginalPaperPreDriverPhase Q)
        (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction k (Fin g))),
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=
        texUnitOriginalRunWork (originalPaperPreDriver P) source other paid start) ∧
    ∃ C : ℝ,0≤C ∧
    ∀ (ordinary : Int→Fin g) (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
      (coins : CoinTable) (n : Nat),0<n →
      (∀ i<n,∃ cmd,source i=some cmd) →
      let c : Configuration (q+extra+1) A B:=⟨mode,fun z=>inputA (ordinary z),fun _=>X.coldB,0,0⟩
      let start:=texActualNonrootPhysicalWrap (u:=10*B^5+1) c (0:Fin 1) 0 0 0
        (none : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      let initial : TexActualVirtualRecordMaterial k g:=⟨fun j z=>if j.val=0 then ordinary z else X.blank,fun _=>0⟩
      ∃ paid mid before logicalMid past,
        texActualVirtualRun source n 0 initial=some (logicalMid,past) ∧
        before.filterMap TrailingReport.reply=past++[texActualVirtualPreReport logicalMid] ∧
        runTrailingToReply (originalPaperPreDriver P) source coins (n+1) paid start=some (mid,before) ∧
        texUnitOriginalRunWork (originalPaperPreDriver P) source coins before.length start=some (mid,before) ∧
        mid.cursor=n ∧ mid.work.header.ordinal=n+1 ∧
        (∃ m : Q,mid.work.header.control=.inputReady m) ∧
        texActualEventIntakeCount (texActualPhysicalEventTrace before)=n ∧
        texActualEventReplyCount (texActualPhysicalEventTrace before)=n+1 ∧
        (∀ r∈before,∀ seen,r.consulted=some seen→seen.position<n) ∧
        (before.length:ℝ)≤C*originalPaperRealRoundRate (n:ℝ) ∧
        (∀ row∈before,∀ i,-Int.ofNat ((4*arena)*n)≤row.workHeadsBefore i ∧
          row.workHeadsBefore i≤Int.ofNat ((4*arena)*n)) ∧
        (∀ i,-Int.ofNat ((2*arena)*(n+1))≤mid.work.header.heads i ∧
          mid.work.header.heads i≤Int.ofNat ((2*arena)*(n+1))) ∧
        ∃ count : Nat,count≤(16*arena+2)*n ∧ ∃ locate : Fin count→Cell 2,
          ∀ t≤before.length,∀ here rs,
            texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (here,rs) →
            ∀ i,∃ j,locate j=(i,here.work.header.heads i):=by
  apply texActualSelectedCompleteFixedArbitrarySourceOnlineFromPositiveLocalMaterial X kPos K startupConstant room
  intro source total coins epoch epochPos
  exact texActualSelectedCompleteFixedPositiveLocalEpochFromConcreteMovingProducerMaterial X kPos K startupConstant epoch room startupRoom 0 source coins
    (positive source total coins epoch epochPos)

end TwoTapes.Physical.Preparation
