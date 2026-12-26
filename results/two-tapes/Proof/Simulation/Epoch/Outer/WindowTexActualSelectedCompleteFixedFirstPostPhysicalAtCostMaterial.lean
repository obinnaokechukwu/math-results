module
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualSelectedCompleteFixedFirstCueAndAllLanePhysicalAtCostMaterial
public import WindowTexActualSelectedCompleteFixedFirstDecisionPhysicalTailAtCostMaterial
public import WindowTexActualSelectedCompleteFixedFirstResetPhysicalPhaseMaterial
public import WindowTexActualSelectedCompleteFixedFirstDecisionAtCostMaterial
public import WindowTexActualFirstPostFourPhysicalPhasesQuietWorkMaterial
public import WindowTexActualFirstAcquiredSlicesMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualSelectedFirstCuePacketCorrectedReadyDecisionLocalCostMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- One actual chosen measured first-decision tail on the once-chosen
finite alphabet and fixed full controller. Named S/P avoid expanding
the entire previous selected telescope. No new physical run assumed. -/
theorem texActualSelectedCompleteFixedFirstPostPhysicalAtCostMaterial {k g K:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s epochStart row price:Nat) (positive:0<s) (Kroom:8≤K) (A1 Bp:Int)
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
      (cost:Fin k→ Nat),
    TexActualSelectedFirstCuePacketCorrectedReadyDecisionLocalCostMaterial X.C.pPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E hk (⟨0,hk⟩:Fin k) X.blank
      S P source coins epochStart price row s K A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode
      ownsA ownsB writesA writesB pack cost →
    TexActualSelectedFirstCueLocalBindingMaterial hk X.C.D X.C.hPositive X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.A.hN X.A.hw X.A.ha X.A.hA X.B.hd X.B.hh X.B.hr X.C.E
      pack.reset pack.cue s (k+10) Bp →
    pack.reset.state=lift (texActualR6Cue79ReturnModeMaterial 0 W hk 0) →
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m)
    let cueN:=2*(2*m)+1
    let cueHigh:=Bp+Int.ofNat s+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat (2*(2*m))
    let capPaid:=2+m+(m+m+2)
    let cueStage:=(if e=0 then 1 else e)+cueN+cueN
    let destPaid:=((2+((Bc-2-Bp).toNat+1)+s)+((4*L+1)+(4*L+1-2*L)))+(cueN+cueN)
    let cueHome:=cueN+((cueHigh-Bp).toNat+1)+s
    pack.cuePaid=capPaid+(1+(cueStage+(if e=0 then 0 else 1+e)+(destPaid+cueN+cueHome))) →
    let B0:=Bp+Int.ofNat s+Int.ofNat (4*L+1+((k+10+1)*m-1))
    let resetClock:=2+K*m+(K*m+(m-(if K%2=0 then m-1 else 0))+2)
    pack.resetPaid=resetClock →
    pack.reset=run S (run S pack.finish 2) pack.resetPaid →
    let resumed:=run S pack.finish 2
    resumed.state=lift (texActualR6FirstResetModeMaterial 0 W 0) →
    resumed.headB=B0+Int.ofNat (m+1) →
    (∀ i≤2,ownsB (resumed.headB-Int.ofNat i)) →
    (∀ i<K*m,ownsA (resumed.headA+Int.ofNat i)∧writesA (resumed.headA+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i)) →
    (∀ i<m,let bits:=texActualFirstReturnSelectedBShortBitsMaterial X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr X.C.hPositive (resumed.tapeB (B0+Int.ofNat i))
      rulerLowBit bits=decide (i=0)∧rulerHighBit bits=decide (i+1=m)) →
    let lanePaid:=texActualLaneClockMaterial cost (k-1+1)+((4*L+1)+(m+m)+(K*m+1))
    let Dp:=Bp+Int.ofNat s
    let H:=Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)
    let scale:=texShortScale s
    let ALo:=Bc-2-Int.ofNat (scale-1)
    let pPaid:=(5*m+1)+1+((Bc-1)-H).toNat+1+1
    let rPaid:=((Bc-2)-H).toNat+1+1
    let readyPaid:=pPaid+3*m+(4*m+2+4*m+1)+rPaid
    let d:=((Bc-1)-H).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+scale
    let decisionPaid:=1+d+rPaid
    let tailPaid:=readyPaid+decisionPaid
    let total:=pack.resetPaid+pack.cuePaid+lanePaid+tailPaid
    let wrap:=fun c:Configuration Q A BSize=>texActualNonrootPhysicalWrap (u:=10*BSize^5+1) c pack.virt pack.ord pack.co pack.cur pack.lat
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let Aobs:=texActualRootSelectedDeepAReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let Bobs:=texActualHeaderDigitObserveMaterial X.B.hd X.B.hr (texEpochRecordGuidePos X.C.hPositive)
    let priorPaid:=(pack.startupPaid+pack.ingressPaid)+(pack.childPaid+2)
    (∃ priorRows,Work priorPaid start=some (wrap resumed,priorRows)) →
    (∀ t≤total,Work t (wrap resumed)=some (wrap (run S resumed t),texTwoTapeOriginalQuietReports (run S resumed) pack.cur pack.ord 0 t)) ∧
    (∀t≤total,(∀z,Aobs ((run S resumed t).tapeA z)=Aobs (resumed.tapeA z)) ∧
        (∀z,Bobs ((run S resumed t).tapeB z)=Bobs (resumed.tapeB z)) ∧ (run S resumed t).state≠returned) ∧
    (∀t≤total,ownsA (run S resumed t).headA∧ownsB (run S resumed t).headB) ∧
    run S resumed total=run S (run S pack.cue lanePaid) tailPaid ∧
    texActualPhysicalEventTrace (texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g))
      (Reply:=Fin k→ Fin g) (run S resumed) pack.cur pack.ord 0 total)=[] :=by
  intro a b A BSize W pos close Q S P raw base U V read marked recordLeft lift returned cueMode readyMode _target start pack cost fields
    binding resetMode L e m Bc cueN cueHigh capPaid cueStage destPaid cueHome cueClock B0 resetClock resetDate resetEq resumed atMode pose approach leaseA leaseB short
    lanePaid Dp H scale ALo pPaid rPaid readyPaid d decisionPaid tailPaid total wrap Work Aobs Bobs priorPaid prior
  obtain ⟨priorRows,priorExactly⟩:=prior
  have reset:=texActualSelectedCompleteFixedFirstResetPhysicalPhaseMaterial X hk K Kroom source coins pack.ord pack.co pack.cur pack.lat
    B0 m (Nat.two_pow_pos e) ownsA ownsB writesA resumed atMode pose approach leaseA leaseB short
  have cueLane:=texActualSelectedCompleteFixedFirstCueAndAllLanePhysicalAtCostMaterial X hk source coins s epochStart row price positive Kroom A1 Bp
    logical ordinal cursor ownsA ownsB writesA writesB start pack cost fields binding resetMode cueClock
  have tail:=texActualSelectedCompleteFixedFirstDecisionPhysicalTailAtCostMaterial X hk source coins s epochStart row price A1 Bp
    logical ordinal cursor ownsA ownsB writesA writesB start pack cost fields
  have mounted:=texActualSelectedCompleteFixedFirstDecisionAtCostMaterial X hk source coins s epochStart row price A1 Bp
    logical ordinal cursor ownsA ownsB writesA writesB start pack cost fields
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,owner⟩:=mounted
  let zero:=lift (texActualR6ZeroModeMaterial 0 W)
  let high:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide:0<2) w)))
  let put:=texActualSharedUnitPutMaterial X.C.pPositive X.B.hd X.B.hh X.B.hr (texEpochRecordGuidePos X.C.hPositive) X.C.E
  let unit:=texActualEpochFixedUnitBankMaterial (a:=A) X.blank read put
  let launch:=texActualEpochFixedUnitLaunchMaterial X.coldB
  have exactOwner : ∀t≤priorPaid+total,∀ z rs,Work t start=some (z,rs)→ ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1) := by
    intro t ht z rs actual
    have clock : priorPaid+total=pack.paid+lanePaid+tailPaid := by
      dsimp [priorPaid,total]
      rw [pack.paidShape]
      omega
    exact owner t (ht.trans_eq clock) z rs actual
  have resetQuiet : ∀t≤pack.resetPaid,Work t (wrap resumed)=some (wrap (run S resumed t),texTwoTapeOriginalQuietReports (run S resumed) pack.cur pack.ord 0 t) := by
    intro t ht
    have virtEq:pack.virt=(0:Fin 1):=Subsingleton.elim _ _
    dsimp [wrap]
    rw [virtEq]
    exact reset.1 t (ht.trans_eq resetDate)
  have resetFields : ∀t≤pack.resetPaid,(∀z,Aobs ((run S resumed t).tapeA z)=Aobs (resumed.tapeA z)) ∧
    (∀z,Bobs ((run S resumed t).tapeB z)=Bobs (resumed.tapeB z))∧(run S resumed t).state≠returned :=
    fun t ht=>reset.2 t (ht.trans_eq resetDate)
  have resetSame : run S resumed pack.resetPaid=pack.reset := resetEq.symm
  have cueSame : run S pack.reset pack.cuePaid=pack.cue := cueLane.1
  have actual:=texActualFirstPostFourPhysicalPhasesQuietWorkMaterial S zero returned launch high unit source coins
    pack.virt pack.ord pack.co pack.cur pack.lat resumed pack.resetPaid pack.cuePaid lanePaid tailPaid priorPaid Aobs Bobs ownsA ownsB start priorRows
  rw [resetSame] at actual
  dsimp only at actual
  rw [cueSame] at actual
  exact actual priorExactly exactOwner resetQuiet tail.1 cueLane.2.2.1 cueLane.2.2.2.2
    resetFields cueLane.2.1 cueLane.2.2.2.1 tail.2

end TwoTapes.Physical.Preparation
