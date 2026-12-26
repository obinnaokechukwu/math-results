module
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualSelectedEnlargedCompleteCoreReadyDecisionWorkMaterial
public import WindowTexActualFirstDecisionMountedTailJoinMaterial
public import WindowTexActualSelectedFirstCuePacketCorrectedReadyDecisionLocalCostMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- One actual chosen measured first-decision tail on the once-chosen
finite alphabet and fixed full controller. Named S/P avoid expanding
the entire previous selected telescope. No new physical run assumed. -/
theorem texActualSelectedCompleteFixedFirstDecisionAtCostMaterial {k g K:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s epochStart row price:Nat) (A1 Bp:Int)
    (logical:TexActualVirtualRecordMaterial k g) (ordinal cursor:Nat)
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
    let target:=lift (if 1+1=2^texShortScale s then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W)
    ∀ (start:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q (10*BSize^5+1) 1 k g))
      (TexTwoTapeOriginalWord A BSize) (OriginalPaperParallelAction k (Fin g)))
      (pack:TexActualSelectedFirstCueParentPacketMaterial X.C.pPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
        X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E (⟨0,hk⟩:Fin k) X.blank
        S P source coins epochStart price row s K (k+10) A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode ownsA ownsB writesA writesB)
      (cost:Fin k→Nat),
    TexActualSelectedFirstCuePacketCorrectedReadyDecisionLocalCostMaterial X.C.pPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E hk (⟨0,hk⟩:Fin k) X.blank
      S P source coins epochStart price row s K A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode
      ownsA ownsB writesA writesB pack cost →
    TexActualFirstDecisionMountedAtCostMaterial X.C.pPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E hk (⟨0,hk⟩:Fin k) X.blank
      S P source coins epochStart price row s K (k+10) A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode
      ownsA ownsB writesA writesB pack target cost :=by
  intro a b A BSize W pos close Q S P raw base U V read marked recordLeft lift returned cueMode readyMode target start pack cost fields
  let hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)):=Nat.mul_pos (Nat.mul_pos X.B.hb (by decide)) (by decide)
  let old:Table 0 A BSize:=fun i=>Fin.elim0 i
  let rest:=texActualSelectedCompleteFixedCoreFallbackMaterial (texActualR6CoreExtraMaterial W) A BSize
  let T:=texActualSelectedCompleteFixedEpochBanksChoiceMaterial X
  let rootEntry:=texActualR6PreparedModeMaterial 0 W
  let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
  have localFields:=fields
  unfold TexActualSelectedFirstCuePacketCorrectedReadyDecisionLocalCostMaterial at fields
  let L:=2^s
  let e:=texShortExponent s
  let m:=2^e
  let scale:=texShortScale s
  let Dp:=Bp+Int.ofNat s
  let W0:=Dp+Int.ofNat (4*L+1)
  let H:=W0+Int.ofNat (6*m)
  let Bc:=Dp+Int.ofNat (4*L+1+(k+10+2)*m)
  let ALo:=Bc-2-Int.ofNat (scale-1)
  let lanePaid:=texActualLaneClockMaterial cost (k-1+1)+((4*L+1)+(m+m)+(K*m+1))
  let ready:=run S pack.cue lanePaid
  let pPaid:=(5*m+1)+1+((Bc-1)-H).toNat+1+1
  let rPaid:=((Bc-2)-H).toNat+1+1
  let readyPaid:=pPaid+3*m+(4*m+2+4*m+1)+rPaid
  let d:=((Bc-1)-H).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+scale
  let decisionPaid:=1+d+rPaid
  let tailPaid:=readyPaid+decisionPaid
  let out:=run S ready tailPaid
  let afterWrap (z:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) z pack.virt pack.ord pack.co pack.cur pack.lat
  let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb
    X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
  let y:=run prep.ready (phaseSpliceView (0:Fin 28) ready) readyPaid
  let z:=run prep.decision (phaseSpliceView (0:Fin 20) y) decisionPaid
  let isLast:Bool:=decide (1+1=2^scale)
  have costReceipt:=fields.1
  have localRun:=fields.2.2.2.2.2.2.2.2
  have mode:ready.state=readyMode:=costReceipt.2.2.2.2.2.2.2.2.2.2.1
  have localMode:z.state=(if 1+1=2^scale then (19:Fin 20) else 15):=localRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have branch:(if 1+1=2^scale then (19:Fin 20) else 15)=(if isLast then (19:Fin 20) else 15):=by
    by_cases h:1+1=2^scale <;> simp [isLast,h]
  have actualMount:=texActualSelectedEnlargedCompleteCoreReadyDecisionWorkMaterial (q:=0) (K:=K)
    X.C.hPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr
    hs X.B.hinner X.C.D X.C.E hk source coins pack.ord pack.co pack.cur pack.lat ownsA ownsB
    old rest T rootEntry X.blank X.coldB ready readyPaid decisionPaid isLast mode localRun.1 localRun.2.1
    (localRun.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (localMode.trans branch)
    (localRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have outMode:out.state=target:=by
    have branch:(if isLast then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W)=
      (if 1+1=2^scale then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W):=by
      by_cases h:1+1=2^scale <;> simp [isLast,h]
    exact actualMount.1.trans (congrArg lift branch)
  have virtEq:pack.virt=(0:Fin 1):=Subsingleton.elim _ _
  have tailWork (t:Nat)(ht:t≤tailPaid):Work t (afterWrap ready)=some
      (afterWrap (run S ready t),texTwoTapeOriginalQuietReports (run S ready) pack.cur pack.ord 0 t):=by
    have h:=actualMount.2.2.2.2.2.1 t ht
    change Work t (texActualNonrootPhysicalWrap (u:=10*BSize^5+1) ready (0:Fin 1) pack.ord pack.co pack.cur pack.lat)=some
      (texActualNonrootPhysicalWrap (u:=10*BSize^5+1) (run S ready t) (0:Fin 1) pack.ord pack.co pack.cur pack.lat,
        texTwoTapeOriginalQuietReports (run S ready) pack.cur pack.ord 0 t) at h
    dsimp only [afterWrap]
    rw [virtEq]
    exact h
  exact texActualFirstDecisionMountedAtCostOfActualTailMaterial X.C.pPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
    X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E hk (⟨0,hk⟩:Fin k) X.blank
    S P source coins epochStart price row s K A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode
    ownsA ownsB writesA writesB pack target cost localFields outMode actualMount.2.1 actualMount.2.2.1 actualMount.2.2.2.1 actualMount.2.2.2.2.1
    tailWork actualMount.2.2.2.2.2.2

end TwoTapes.Physical.Preparation
