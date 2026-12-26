module
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualSelectedCompleteFixedCoreStaticMaterial
public import WindowTexActualSelectedCompleteFixedFirstDecisionAtCostMaterial
public import WindowTexActualSelectedFirstCueBoundariesAndSlicesAndShelfAndTimelineAndClocksMaterial
public import WindowTexActualSelectedFirstCuePacketCorrectedReadyDecisionLocalCostMaterial
public import WindowTexActualEnlargedRecursiveStartupGrantsFromFrameInputMaterial
public import WindowTexActualCueRawStopAndResetEvidenceMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule


/-- Named actual selected first moving decision receipt with one acquired child and the original Work slices. -/
def TexActualSelectedCompleteFixedFirstDecisionSlicesTimelineRawOutputMaterial {k g K:Nat}{OA:Type}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s epochStart row price:Nat) (_positive:0<s) (_Kroom:8≤K) (A1 Bp:Int)
    (logical:TexActualVirtualRecordMaterial k g) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (permanentA:Option (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA X.C.p (TexActualEpochBaseAMaterial X.C.perm X.C.guides))
      (TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p (UnitRulerB X.base)))→OA)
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
    ∀ (_c:Configuration Q A BSize), Prop :=
  fun c =>
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let b:=UnitRulerB X.base
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let BSize:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
       X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
       X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)):=Nat.mul_pos (Nat.mul_pos X.B.hb (by decide)) (by decide)
    let rawFull:=texActualSelectedFullStartupRawTable X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive
      X.B.hB X.B.hd X.B.hr hs X.B.hinner
      (texFixedActualOriginalPrepared116Material X.A.ha X.A.hA X.C.pPositive X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr hs X.B.hinner) (k+10) K
    let oldFull:=texActualSelectedOuterStartupTable X.C.hPositive rawFull
    let full:=texActualR6EnlargedCleanGuidedFullStartupMaterial X.C.D X.C.hPositive (k+10) rawFull
      (fun w:Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide:0<2) w))))
    let allocatorStop:=texActualSelectedCompleteFixedAllocatorStopChoiceMaterial k K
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
    let gr:=texEpochRecordGuidePos X.C.hPositive
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let cueMode:=lift (texActualR6FirstOrderEntryMaterial 0 W (texActualFirstOrderAllLaneRoomMaterial k hk))
    let readyMode:=lift (texActualR6MovingFirstReadyModeMaterial 0 W)
    let target:=lift (if 1+1=2^texShortScale s then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W)
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let u:=texShortScale s
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m)
    let start:=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) c (0:Fin 1) ordinal coin cursor latch
    ∃ (pack:TexActualSelectedFirstCueParentPacketMaterial X.C.pPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
        X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E (⟨0,hk⟩:Fin k) X.blank
        S P source coins epochStart price row s K (k+10) A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode ownsA ownsB writesA writesB)
      (cost:Fin k→Nat),
    TexActualFirstDecisionMountedAtCostMaterial X.C.pPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E hk (⟨0,hk⟩:Fin k) X.blank
      S P source coins epochStart price row s K (k+10) A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode
      ownsA ownsB writesA writesB pack target cost ∧
    (∀ i≤4*L,recordLeft (pack.cue.tapeB (Bp+Int.ofNat s+Int.ofNat i))=decide (i=0) ∧
      texActualFirstReturnBEndMaterial X.B.hd X.B.hh X.B.hr gr (pack.cue.tapeB (Bp+Int.ofNat s+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0)) ∧
    TexActualSelectedFirstCueLocalBindingMaterial hk X.C.D X.C.hPositive X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB
      X.A.hN X.A.hw X.A.ha X.A.hA X.B.hd X.B.hh X.B.hr X.C.E pack.reset pack.cue s (k+10) Bp ∧
    (∀ j<2^u,∀ t<K*m,let z:=A1+Int.ofNat (j*(K*m)+t)
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive (pack.cue.tapeA z)))=decide (t=0) ∧
      stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA X.C.p a) (Nat.zero_lt_succ 1) (pack.cue.tapeA z)=
        (if j=0 then if t+1=K*m then (1:Fin 2) else 0 else if j+1=2^u ∧ t=0 then 1 else 0)) ∧
    texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (pack.cue.tapeB (Bc-1))=1 ∧
    TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA A1 Bc e K (k+10+15)
      (pack.startupPaid+pack.ingressPaid) pack.childPaid pack.resetPaid c pack.child pack.finish
      (0:Fin 1) pack.virt ordinal coin cursor pack.ord pack.co pack.cur latch pack.lat logical pack.logicalOut pack.childRows ownsA ownsB ∧
    TexActualSelectedFirstCuePacketCorrectedReadyDecisionLocalCostMaterial X.C.pPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E hk (⟨0,hk⟩:Fin k) X.blank
      S P source coins epochStart price row s K A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode
      ownsA ownsB writesA writesB pack cost ∧
      TexActualCueRawStopAndResetEvidenceMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
        oldFull (texActualSelectedFullStartupOuterSeed (k+10) K (phaseSpliceView (0:Fin 116) c)) allocatorStop
        A1 (K*m) pack.reached.tapeA pack.reset.tapeA ∧
      (TexActualCueShelfRawStopEvidenceMaterial
        (fun w=>texRefinedActualShortShelfObservation X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld (texEpochRecordGuidePos X.C.hPositive) w))
        oldFull (texActualSelectedFullStartupOuterSeed (k+10) K (phaseSpliceView (0:Fin 116) c)) allocatorStop
        Bp e pack.cue.tapeB ∧
      pack.reset.state=lift (texActualR6CoreModeMaterial 0 W 6 (texActualR6Cue79ReturnEmbedIndexMaterial W hk 0)) ∧
      (let cueN:=2*(2*m)+1
       let cueHigh:=Bp+Int.ofNat s+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat (2*(2*m))
       let capPaid:=2+m+(m+m+2)
       let cueStage:=(if e=0 then 1 else e)+cueN+cueN
       let destPaid:=((2+((Bc-2-Bp).toNat+1)+s)+((4*L+1)+(4*L+1-2*L)))+(cueN+cueN)
       let cueHome:=cueN+((cueHigh-Bp).toNat+1)+s
       pack.cuePaid=capPaid+(1+(cueStage+(if e=0 then 0 else 1+e)+(destPaid+cueN+cueHome)))) ∧
      pack.reset=run S (run S pack.finish 2) pack.resetPaid ∧
      pack.cue=run S pack.reset pack.cuePaid ∧
      (∀ z,z<Bc-1→stationarySlotOld (texEpochRecordGuidePos X.C.hPositive) (pack.reset.tapeB z)=
        stationarySlotOld (texEpochRecordGuidePos X.C.hPositive) (pack.reached.tapeB z)) ∧
      (∃ time:Nat,
        let seed:=texActualSelectedFullStartupOuterSeed (k+10) K (phaseSpliceView (0:Fin 116) c)
        let cornerAt:=time+1+(K*L+((if K%2=0 then 1 else m)+1))
        let beforeBp:=run S c cornerAt
        let bpPaid:=1+(((k+10)+2)*(m+m)+4*(L+L))+(s+1)
        (∀ t<time,(run oldFull seed t).state≠allocatorStop) ∧ (run oldFull seed time).state=allocatorStop ∧
        pack.startupPaid=cornerAt+(bpPaid+1) ∧ pack.reached=run S c pack.startupPaid ∧
        beforeBp.tapeB=(run full seed time).tapeB ∧
        (∀ z,texActualBpIngressProtectedFieldsMaterial X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (pack.reached.tapeB z)=
          texActualBpIngressProtectedFieldsMaterial X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (beforeBp.tapeB z))) ∧
      (let center:=fun _ : Fin k=>2*L
       let stageLen:=((Bc-2)-Bp).toNat+1
       let stageCut:=(1+(4*m+2))+((4*m+1)+((Bc-2-Bp).toNat+1+s))
       let n:=4*m+1
       let bill:=fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
       let stagePaid:=stageLen+(stageCut+(List.ofFn bill).sum)
       let aTime:=((Bc-1)-(Bp+Int.ofNat s)).toNat+1+1
       let pTime:=(s+1)+(e+(e+e))+s
       let localPaid:=if e=0 then aTime+11+2 else pTime+aTime+(e+(e+e)+2+e)+(n+(n+n+(e+e)))
       pack.ingressPaid=stagePaid+1+localPaid) ∧
      pack.resetPaid=2+K*m+(K*m+(m-(if K%2=0 then m-1 else 0))+2) ∧
      (∀ z,z<Bc-1→z≠Bc-2→pack.reset.tapeB z=pack.reached.tapeB z))

end TwoTapes.Physical.Preparation
