module
public import WindowTexActualSelectedCompleteFixedDyadicBoundaryFromPositiveLocalMaterial
public import WindowTexActualSelectedFixedMeasuredFiniteInputEndpointMaterial
public import WindowTexActualRunWorkReplaysConsultedSourceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The main upper theorem's actual general finite input endpoint
for the once-selected literal same-X machine. The sole missing
execution premise is exactly native e5221192's positive-local
strong-induction clause on the actual epochs of total sources.
For each arbitrary finite command word of length T≥1, actual
cold44 and the actual measured dyadic induction supply the
required prefix. All earlier checked finite control, no-coin,
source-correct report cut, exact shifted F(T) time and finite
linear visited-cell enumeration then apply to that very run.
The manuscript states T≥1; no false zero-time initial report
claim is made for T=0. -/
theorem texActualSelectedCompleteFixedGeneralOnlineFromPositiveLocalMaterial {k g : Nat}
    (X : TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (kPos : 0<k)
    (K startupConstant : Nat) (room : 8≤K)
    (positive : ∀ (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))),
      (∀ i,∃ cmd,source i=some cmd) → ∀ (coins : CoinTable) (epoch : Nat),0<epoch→
      TexActualSelectedCompleteFixedPositiveLocalEpochMaterial X kPos K startupConstant epoch 0 source coins):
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
    let _S:=texActualSelectedCompleteFixedSentinelChoiceMaterial X kPos K
    let DO:=texActualEpochNamedBankMaterial q T 0
    let mode:=Fin.castSucc (texActualEpochStaticBankModeMaterial DO (0:Fin 12))
    let inputA:=texActualEpochRootProductOrdinaryInputWordMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.C.EP X.C.EG X.coldA X.blank
    let _price:=texOriginalActualFixedGlobalPrice k K (k+10) startupConstant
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
    ∀ (ordinary : Int→Fin g) (commands : List (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
      (_positive : 0<commands.length),
      let n:=commands.length
      let c : Configuration (q+extra+1) A B:=⟨mode,fun z=>inputA (ordinary z),fun _=>X.coldB,0,0⟩
      let start:=texActualNonrootPhysicalWrap (u:=10*B^5+1) c (0:Fin 1) 0 0 0
        (none : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      let initial : TexActualVirtualRecordMaterial k g:=⟨fun j z=>if j.val=0 then ordinary z else X.blank,fun _=>0⟩
      let short:=texActualFiniteCommandSourceMaterial commands
      ∃ paid mid before logicalMid past,
        texActualVirtualRun short n 0 initial=some (logicalMid,past) ∧
        before.filterMap TrailingReport.reply=past++[texActualVirtualPreReport logicalMid] ∧
        runTrailingToReply (originalPaperPreDriver P) short coins (n+1) paid start=some (mid,before) ∧
        texUnitOriginalRunWork (originalPaperPreDriver P) short coins before.length start=some (mid,before) ∧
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
          (∀ t≤before.length,∀ here rs,
            texUnitOriginalRunWork (originalPaperPreDriver P) short coins t start=some (here,rs) →
            ∀ i,∃ j,locate j=(i,here.work.header.heads i)) ∧
          (∀ source : CommandSchedule (OriginalPaperParallelAction k (Fin g)),
            (∀ i<n,short i=source i) →
            texActualVirtualRun source n 0 initial=some (logicalMid,past) ∧
            runTrailingToReply (originalPaperPreDriver P) source coins (n+1) paid start=some (mid,before) ∧
            texUnitOriginalRunWork (originalPaperPreDriver P) source coins before.length start=some (mid,before) ∧
            ∀ t≤before.length,∀ here rs,
              texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (here,rs) →
              ∀ i,∃ j,locate j=(i,here.work.header.heads i)):=by
  intro W q a A B T pos close extra Q P S DO mode inputA price arena
  let gr:=texEpochRecordGuidePos X.C.hPositive
  let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide : 0<2) w)))
  let zeroMode:=texActualEpochSentinelOldModeMaterial pos.count close.count (texActualR6ZeroModeMaterial 0 W)
  let returned:=texActualEpochSentinelOldModeMaterial pos.count close.count (texActualR6ReturnedModeMaterial 0 W)
  let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB X.base))))) X.A.ha X.B.hinner
    (fun _=>false) (fun _=>false) (fun _=>false)
  let baseCodec:=texPreparedBankCountCodec X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr raw
  let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec baseCodec X.C.hPositive)
  let V:=texNestedChildRecordView X.C.pPositive (⟨fun d l=>(X.C.E d l).1,fun d l=>(X.C.E d l).2⟩ : TexStationaryRecordView X.C.p k g)
  let read:=fun w j=>V.symbol (U.keepB w) j
  let put:=texActualSharedUnitPutMaterial X.C.pPositive X.B.hd X.B.hh X.B.hr gr X.C.E
  let launch:=texActualEpochFixedUnitLaunchMaterial X.coldB
  obtain ⟨control,alphabet,noCoin,coinIndependent,C,nonneg,endpoint⟩:=
    texActualSelectedFixedMeasuredFiniteInputEndpointMaterial S zeroMode returned launch high X.blank read put price arena
  refine ⟨control,alphabet,noCoin,coinIndependent,C,nonneg,?_⟩
  intro ordinary commands coins positiveLength n c start initial short
  let extended:=texActualFiniteCommandExtensionMaterial commands (texActualFiniteParallelPaddingMaterial X.blank)
  have totalSource : ∀ i,∃ cmd,extended i=some cmd:=
    (texActualFiniteCommandExtensionAgreementMaterial commands (texActualFiniteParallelPaddingMaterial X.blank)).2
  obtain ⟨packet⟩:=texActualSelectedCompleteFixedDyadicBoundaryFromPositiveLocalMaterial X kPos K startupConstant room ordinary 0
    extended totalSource coins (positive extended totalSource coins) ((n+1).log2)
  let finish:=texActualNonrootPhysicalWrap (u:=10*B^5+1) packet.finish packet.virt packet.ordinal packet.coin packet.cursor packet.latch
  let origin : Fin 2→Int:=fun _=>0
  have originEq : (fun i : Fin 2=>if i=0 then (0:Int) else 0)=origin:=by
    funext i
    change (if i=0 then (0:Int) else 0)=0
    simp
  have measured : TexActualOuterMeasuredPrefixMaterial P extended coins price arena ((n+1).log2+1) packet.paid
      (fun i=>if i=0 then (0:Int) else 0) start finish packet.rows initial packet.logical packet.reports packet.trees:=packet.measured
  have changeShape : (((n+1).log2+1),(fun i : Fin 2=>if i=0 then (0:Int) else 0))=
      ((1+(n+1).log2),origin):=Prod.ext (Nat.add_comm _ _) originEq
  have moved : TexActualOuterMeasuredPrefixMaterial P extended coins price arena (1+(n+1).log2) packet.paid
      origin start finish packet.rows initial packet.logical packet.reports packet.trees:=
    Eq.mp (congrArg (fun shape : Nat×(Fin 2→Int)=>
      TexActualOuterMeasuredPrefixMaterial P extended coins price arena shape.1 packet.paid
        shape.2 start finish packet.rows initial packet.logical packet.reports packet.trees) changeShape) measured
  obtain ⟨mid,before,logicalMid,past,virtual,written,cut,work,cursor,ordinal,pending,intakes,replies,_values,consults,
      rate,space,_visits,finalSpace,count,countBound,locate,cover⟩:=
    endpoint commands coins packet.paid origin start finish packet.rows initial packet.logical packet.reports packet.trees
      positiveLength rfl moved
  have spatialRows : ∀ row∈before,∀ i,-Int.ofNat ((4*arena)*n)≤row.workHeadsBefore i ∧
      row.workHeadsBefore i≤Int.ofNat ((4*arena)*n):=by
    intro row member i
    simpa only [origin,Int.zero_sub,Int.zero_add] using space row member i
  have spatialFinal : ∀ i,-Int.ofNat ((2*arena)*(n+1))≤mid.work.header.heads i ∧
      mid.work.header.heads i≤Int.ofNat ((2*arena)*(n+1)):=by
    intro i
    simpa only [origin,Int.zero_sub,Int.zero_add] using finalSpace i
  refine ⟨packet.paid,mid,before,logicalMid,past,virtual,written,cut,work,cursor,ordinal,pending,intakes,replies,
    consults,rate,spatialRows,spatialFinal,count,countBound,locate,cover,?_⟩
  intro source same
  have sourceVirtual : texActualVirtualRun source n 0 initial=some (logicalMid,past):=by
    rw [texActualVirtualRunSameSourcePrefixMaterial source short n 0 initial (by intro i hi;simpa only [Nat.zero_add] using (same i hi).symm)]
    exact virtual
  have agree : ∀ row∈before,∀ seen,row.consulted=some seen→short seen.position=source seen.position:=
    fun row member seen h=>same seen.position (consults row member seen h)
  let M:=originalPaperPreDriver P
  have otherCut:=trailing_original_observed_run_replays_consulted_source M short source coins (n+1) packet.paid cut agree
  have otherWork:=texActualRunWorkReplaysConsultedSourceMaterial M short source coins before.length work agree
  refine ⟨sourceVirtual,otherCut,otherWork,?_⟩
  intro t ht here rs other i
  have full : texUnitOriginalRunWork M short coins (t+(before.length-t)) start=some (mid,before):=by
    rw [show t+(before.length-t)=before.length by omega]
    exact work
  obtain ⟨left,head,tail,actual,_rest,eq⟩:=texActualRunWorkSplitAtMaterial M short coins t (before.length-t) full
  have prefixAgree : ∀ row∈head,∀ seen,row.consulted=some seen→short seen.position=source seen.position:=by
    intro row member seen h
    exact agree row (by rw [eq];exact List.mem_append.mpr (Or.inl member)) seen h
  have replay:=texActualRunWorkReplaysConsultedSourceMaterial M short source coins t actual prefixAgree
  have sameHere : left=here:=congrArg Prod.fst (Option.some.inj (replay.symm.trans other))
  rw [←sameHere]
  exact cover t ht left head actual i

end TwoTapes.Physical.Preparation
