module
public import WindowTexActualSelectedCompleteFixedFirstCausalAtCostMaterial
public import WindowTexActualSelectedCompleteFixedStartupTimelineBillCapMaterial
public import WindowTexActualSelectedCompleteFixedFirstCausalDatumTariffMaterial
public import WindowTexActualCausalParentPhysicalQuietPatchMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual pointwise first edge from one already selected measured pack and cost, with its exact proved startup/first tariff. The observed allocator, child tree and moving inlet clock are the same; no new existential pack choice. -/
theorem texActualSelectedCompleteFixedFirstPhysicalEdgeAtCostMaterial {k g K:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s epochStart row price startupConstant:Nat) (positive:0<s) (Kroom:8≤K) (A1 Bp:Int)
    (logical:TexActualVirtualRecordMaterial k g) (ordinal cursor:Nat)
    (ownsA ownsB writesA writesB:Int→ Prop):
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
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) X.A.ha X.B.hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base X.C.hPositive)
    let V:=texNestedChildRecordView X.C.pPositive (⟨fun d l=>(X.C.E d l).1,fun d l=>(X.C.E d l).2⟩ : TexStationaryRecordView X.C.p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let recordLeft:=texEpochRecordLeftRead X.C.hPositive
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let cueMode:=lift (texActualR6FirstOrderEntryMaterial 0 W (texActualFirstOrderAllLaneRoomMaterial k hk))
    let readyMode:=lift (texActualR6MovingFirstReadyModeMaterial 0 W)
    let _target:=lift (if 1+1=2^texShortScale s then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W)
    ∀ (start:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q (10*BSize^5+1) 1 k g))
      (TexTwoTapeOriginalWord A BSize) (OriginalPaperParallelAction k (Fin g)))
      (pack:TexActualSelectedFirstCueParentPacketMaterial X.C.pPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
        X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E (⟨0,hk⟩:Fin k) X.blank
        S P source coins epochStart price row s K (k+10) A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode ownsA ownsB writesA writesB)
      (parent:Configuration Q A BSize) (coin:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) (cost:Fin k→ Nat),
    TexActualSelectedFirstCuePacketCorrectedReadyDecisionLocalCostMaterial X.C.pPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E hk (⟨0,hk⟩:Fin k) X.blank
      S P source coins epochStart price row s K A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode
      ownsA ownsB writesA writesB pack cost →
    start=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) parent (0:Fin 1) ordinal coin cursor latch →
    let zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let entry:=lift (texActualR6PreparedModeMaterial 0 W)
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let high:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide:0<2) w)))
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K (k+10+15)
      A1 Bp parent logical ordinal cursor ownsA ownsB writesA writesB →
    let hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)):=Nat.mul_pos (Nat.mul_pos X.B.hb (by decide)) (by decide)
    let rawFull:=texActualSelectedFullStartupRawTable X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive
      X.B.hB X.B.hd X.B.hr hs X.B.hinner
      (texFixedActualOriginalPrepared116Material X.A.ha X.A.hA X.C.pPositive X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr hs X.B.hinner) (k+10) K
    let oldFull:=texActualSelectedOuterStartupTable X.C.hPositive rawFull
    let allocatorStop:=texActualSelectedCompleteFixedAllocatorStopChoiceMaterial k K
    ∀ observed:Nat,
    let rawSeed:=texActualSelectedFullStartupOuterSeed (k+10) K (phaseSpliceView (0:Fin 116) parent)
    (∀t<observed,(run oldFull rawSeed t).state≠allocatorStop) →
    (run oldFull rawSeed observed).state=allocatorStop →
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let scale:=texShortScale s
    let Dp:=Bp+Int.ofNat s
    let Bc:=Dp+Int.ofNat (4*L+1+(k+10+2)*m)
    let _B0:=Dp+Int.ofNat (4*L+1+((k+10+1)*m-1))
    let preCut:=(observed+1)+(K*L+((if K%2=0 then 1 else m)+1))+
      ((1+((k+10+2)*(m+m)+4*(L+L))+(s+1))+1)
    let center:=fun _ : Fin k=>2*L
    let stageLen:=((Bc-2)-Bp).toNat+1
    let stageCut:=(1+(4*m+2))+((4*m+1)+((Bc-2-Bp).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let stagePaid:=stageLen+(stageCut+(List.ofFn bill).sum)
    let aTime:=((Bc-1)-Dp).toNat+1+1
    let pTime:=(s+1)+(e+(e+e))+s
    let branchPaid:=if e=0 then aTime+11+2 else pTime+aTime+(e+(e+e)+2+e)+(n+(n+n+(e+e)))
    let ingressPaid:=stagePaid+1+branchPaid
    pack.startupPaid=preCut → pack.ingressPaid=ingressPaid → pack.reached=run S parent preCut →
    (∀z,z<Bc-1→ stationarySlotOld (texEpochRecordGuidePos X.C.hPositive) (pack.reset.tapeB z)=stationarySlotOld (texEpochRecordGuidePos X.C.hPositive) (pack.reached.tapeB z)) →
    let Aobs:=texActualRootSelectedDeepAReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let _Bobs:=texActualHeaderDigitObserveMaterial X.B.hd X.B.hr (texEpochRecordGuidePos X.C.hPositive)
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A BSize)=>match w with
      | some (.inl x)=>some (Aobs x)
      | _=>none
    let observe:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive
    let prePaid:=pack.startupPaid+pack.ingressPaid
    TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA A1 Bc e K (k+10+15) prePaid pack.childPaid pack.resetPaid
      parent pack.child pack.finish (0:Fin 1) pack.virt ordinal coin cursor pack.ord pack.co pack.cur latch pack.lat logical pack.logicalOut pack.childRows ownsA ownsB →
    TexActualSelectedFirstCueLocalBindingMaterial hk X.C.D X.C.hPositive X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.A.hN X.A.hw X.A.ha X.A.hA X.B.hd X.B.hh X.B.hr X.C.E
      pack.reset pack.cue s (k+10) Bp →
    pack.reset.state=lift (texActualR6Cue79ReturnModeMaterial 0 W hk 0) →
    let cueN:=2*(2*m)+1
    let cueHigh:=Dp+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat (2*(2*m))
    let capPaid:=2+m+(m+m+2)
    let cueStage:=(if e=0 then 1 else e)+cueN+cueN
    let destPaid:=((2+((Bc-2-Bp).toNat+1)+s)+((4*L+1)+(4*L+1-2*L)))+(cueN+cueN)
    let cueHome:=cueN+((cueHigh-Bp).toNat+1)+s
    pack.cuePaid=capPaid+(1+(cueStage+(if e=0 then 0 else 1+e)+(destPaid+cueN+cueHome))) →
    let resetClock:=2+K*m+(K*m+(m-(if K%2=0 then m-1 else 0))+2)
    pack.resetPaid=resetClock →
    pack.reset=run S (run S pack.finish 2) pack.resetPaid →
    (∀z,ownsA z→ A1≤z∧z<A1+Int.ofNat (K*L)) →
    (∀z,ownsB z→ Bp≤z∧z<Bp+Int.ofNat ((k+10+15)*L)) →
    (4*(k+10)+2*K+115≤startupConstant) →
    let _resumed:=run S pack.finish 2
    let lanePaid:=texActualLaneClockMaterial cost (k-1+1)+((4*L+1)+(m+m)+(K*m+1))
    let H:=Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)
    let ALo:=Bc-2-Int.ofNat (scale-1)
    let pPaid:=(5*m+1)+1+((Bc-1)-H).toNat+1+1
    let rPaid:=((Bc-2)-H).toNat+1+1
    let readyPaid:=pPaid+3*m+(4*m+2+4*m+1)+rPaid
    let d:=((Bc-1)-H).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+scale
    let decisionPaid:=1+d+rPaid
    let tailPaid:=readyPaid+decisionPaid
    let postPaid:=pack.resetPaid+pack.cuePaid+lanePaid+tailPaid
    let out:=run S (run S pack.cue lanePaid) tailPaid
    let wrap:=fun c:Configuration Q A BSize=>texActualNonrootPhysicalWrap (u:=10*BSize^5+1) c pack.virt pack.ord pack.co pack.cur pack.lat
    let y:=wrap out
    let _Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A BSize)=>match w with
      | some (.inr z)=>some (token z,first z,last z)
      | _=>none
    let fence:=fun z:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q (10*BSize^5+1) 1 k g))
      (TexTwoTapeOriginalWord A BSize) (OriginalPaperParallelAction k (Fin g))=>
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
       A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*L)∧
       Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat ((k+10+15)*L)) ∧
      (∀i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (start.work.tape (1,Bp+Int.ofNat i))) ∧
      (∀j,permanentA (z.work.tape (0,j))=permanentA (start.work.tape (0,j)))
    ∃ datum:TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g),
      TexActualCausalParentPhysicalEdgeMaterial P source coins observe Dp L fence (TexActualWrappedFrameAtReturned returned A1 Bp)
        read marked epochStart price e row (arity s) 0 (start,logical) (y,pack.logicalOut) datum ∧
      datum.prePaid=prePaid ∧ datum.childPaid=pack.childPaid ∧ datum.postPaid=postPaid ∧ datum.tree=pack.tree ∧
      datum.prePaid+2+datum.postPaid≤(startupConstant+(7*K+8*(k+10)+166+48*k+k*(7*K+190+2*(k+10+2)+2*k)))*L ∧
      (∀ i≤4*L,recordLeft (out.tapeB (Dp+Int.ofNat i))=decide (i=0)) :=by
  intro a b A BSize W pos close Q S P raw base U V read marked recordLeft lift returned cueMode readyMode _target start pack parent coin latch cost costFields startEq
    zero entry token first last high input hs rawFull oldFull allocatorStop observed rawSeed firstOld hitOld
    L e m scale Dp Bc B0 preCut center stageLen stageCut n bill stagePaid aTime pTime branchPaid ingressPaid
    startupDate ingressDate reachedEq rawHold Aobs Bobs permanentA observe prePaid acquired binding resetMode cueN cueHigh capPaid cueStage destPaid cueHome
    cueClock resetClock resetDate resetEq insideA insideB startupRoom resumed lanePaid H ALo pPaid rPaid readyPaid d decisionPaid tailPaid postPaid out wrap y Work headerObserve fence
  have actual:=texActualSelectedCompleteFixedFirstCausalAtCostMaterial X hk source coins s epochStart row price positive Kroom A1 Bp
    logical ordinal cursor ownsA ownsB writesA writesB start pack parent coin latch cost costFields startEq input observed firstOld hitOld
    startupDate ingressDate reachedEq rawHold acquired binding resetMode cueClock resetDate resetEq insideA insideB
  obtain ⟨datum,preAt,childAt,postAt,treeAt,work,virtual,events,allFence,childEvidence,avoid,station,left⟩:=actual
  have startupCap:=texActualSelectedCompleteFixedStartupTimelineBillCapMaterial X hk source coins s epochStart row positive Kroom A1 Bp
    logical ordinal coin cursor latch ownsA ownsB writesA writesB parent input observed firstOld hitOld pack.startupPaid startupDate
  have tariff:=texActualSelectedCompleteFixedFirstCausalDatumTariffMaterial X hk source coins s epochStart row price startupConstant positive Kroom A1 Bp
    logical ordinal cursor ownsA ownsB writesA writesB start pack cost costFields ingressDate cueClock resetDate startupRoom startupCap datum preAt postAt
  have observedStation:∀ i≤4*L,observe (y.work.tape (1,Dp+Int.ofNat i))=observe (start.work.tape (1,Dp+Int.ofNat i)):=by
    intro i hi
    rw [startEq]
    exact station i hi
  exact ⟨datum,⟨work,virtual,events,allFence,childEvidence,avoid,observedStation⟩,preAt,childAt,postAt,treeAt,tariff,left⟩

end TwoTapes.Physical.Preparation
