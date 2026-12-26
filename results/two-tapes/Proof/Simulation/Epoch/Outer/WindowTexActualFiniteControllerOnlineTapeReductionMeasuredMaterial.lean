module
public import WindowTexActualFixedFiniteAlphabetOnlineTapeReductionMeasuredMaterial
public import WindowTexActualEpochRootProductOrdinaryInputMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Public semantic upper endpoint, abstracting away the internal
physical bank layout. A single finite deterministic controller and
finite tape alphabet, an injective cold input letter encoding and a
fixed blank second physical tape are chosen before any source or
horizon. The exact online reports, intake events, no future read,
paid Work and linear visited-cell bound are those of the same
selected physical machine. -/
theorem texActualFiniteControllerOnlineTapeReductionMeasuredMaterial
    (k g : Nat) (kPos : 0<k) (gPos : 0<g):
    ∃ (Q Sym : Type) (states symbols arena : Nat)
      (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
      (startMode : Q) (inputLetter : Fin g → Sym) (coldLetter : Sym) (blank : Fin g),
    Nonempty (OriginalPaperPreDriverPhase Q≃Fin states) ∧
    Nonempty (Sym≃Fin symbols) ∧
    Function.Injective inputLetter ∧ (∀ x,coldLetter≠inputLetter x) ∧
    (∀ st xs,P.asks st xs=false) ∧
    (∀ (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins other : CoinTable)
      (paid : Nat) (start : TrailingState 2 (OriginalPaperPreDriverPhase Q)
        (Sym) (OriginalPaperParallelAction k (Fin g))),
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=
        texUnitOriginalRunWork (originalPaperPreDriver P) source other paid start) ∧
    ∃ C : ℝ,0≤C ∧
    ∀ (ordinary : Int→Fin g) (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
      (coins : CoinTable) (n : Nat),0<n →
      (∀ i<n,∃ cmd,source i=some cmd) →
      let start : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)):=
        ⟨⟨⟨.working startMode,fun i=>if i=0 then (0:Int) else 0,0,0⟩,
          fun z=>some (if z.1=0 then inputLetter (ordinary z.2) else coldLetter)⟩,0,none⟩
      let initial : TexActualVirtualRecordMaterial k g:=⟨fun j z=>if j.val=0 then ordinary z else blank,fun _=>0⟩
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
            ∀ i,∃ j,locate j=(i,here.work.header.heads i) :=by
  obtain ⟨X,actual⟩:=texActualFixedFiniteAlphabetOnlineTapeReductionMeasuredMaterial k g kPos gPos
  let K : Nat := 8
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
  have injective : Function.Injective inputA:=by
    intro x y eq
    let j : Fin k:=⟨0,kPos⟩
    have xfield:=(texActualEpochRootProductOrdinaryInputFieldsMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.C.EP X.C.EG X.coldA X.blank x).1 j
    have yfield:=(texActualEpochRootProductOrdinaryInputFieldsMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.C.EP X.C.EG X.coldA X.blank y).1 j
    have fieldEq:=congrArg (fun w:Fin A=>texActualRootSelectedPermanentReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.C.EP w j) eq
    exact congrArg Prod.fst (xfield.symm.trans (fieldEq.trans yfield))
  have letterInjective:Function.Injective (fun c:Fin g=>(Sum.inl (inputA c):TexTwoTapeOriginalWord A B)):=by
    intro x y eq
    exact injective (Sum.inl.inj eq)
  have coldApart:∀ x:Fin g,(Sum.inr X.coldB:TexTwoTapeOriginalWord A B)≠Sum.inl (inputA x):=by
    intro x eq
    cases eq
  refine ⟨Q,TexTwoTapeOriginalWord A B,
    texActualFixedSplitControlWidthMaterial (q+extra+1) (10*B^5+1) 1 k g+
      texActualFixedSplitControlWidthMaterial (q+extra+1) (10*B^5+1) 1 k g,
    A+B,arena,P,.inl (mode,(0:Fin 1)),fun x=>Sum.inl (inputA x),Sum.inr X.coldB,X.blank,?_⟩
  obtain ⟨finiteState,finiteSymbol,noCoin,coinIndependent,realBound⟩:=actual
  exact ⟨finiteState,finiteSymbol,letterInjective,coldApart,noCoin,coinIndependent,realBound⟩

end TwoTapes.Physical.Preparation
