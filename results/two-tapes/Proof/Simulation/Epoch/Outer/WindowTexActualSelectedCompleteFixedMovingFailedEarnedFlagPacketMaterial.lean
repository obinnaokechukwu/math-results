module
public import WindowTexActualMovingEarnedFlagChartMaterial
public import WindowTexActualSelectedCompleteFixedMovingFailedFlagWithLocalChartMaterial
public import WindowTexActualSelectedCompleteFixedFailedFlagFromReturnedStageMaterial
public import WindowTexActualMovingEndingFlagLocalTransportMaterial
public import WindowTexActualEnlargedMovingEndingGrantsMaterial
public import WindowTexOriginalActualRetireSavedAndFlag

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The genuine true-last local flag writes one outer A bit and pays precisely one tick. The selected fixed S mounts that exact original bank without a saved retirement. -/
theorem texActualSelectedCompleteFixedMovingFailedEarnedFlagPacketMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB:Int → Prop)
    (s n:Nat)(positive:0<s)(Kroom:8≤K)(ordinary:1+n+1<2^texShortScale s)(A1 Bp:Int)
    (center:Fin k → Int)(reverse:Fin k → Bool)(used:Fin k → Nat)(logicalIn logicalOut:TexActualVirtualRecordMaterial k g)(childCursor:Nat)(semanticRows:List (Fin k → Fin g))
    (actual:texActualVirtualRun source (2^texShortExponent s) childCursor logicalIn=some (logicalOut,semanticRows)):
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
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let wrap (x:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) x (0:Fin 1) ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let e:=texShortExponent s
    let j:=1+n
    let Aj:=A1+Int.ofNat (j*(K*m))
    let W0:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let _H:=W0+Int.ofNat (6*m)
    let Bc:=W0+Int.ofNat ((k+10+2)*m)
    let B0:=W0+Int.ofNat (((k+10+1)*m)-1)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let gr:=texEpochRecordGuidePos X.C.hPositive
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr)
    let nav:=texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let initial:Fin (texActualDetectorAllFitCount k):=⟨0,Nat.mul_pos (by decide:0<90) (Nat.succ_pos (k-1))⟩
    ∀ (before resumed reached:Configuration Q A BSize)(returnPaid:Nat),
    TexActualMovingReturnedPhysicalStageMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
      (lift (texActualR6MovingFitModeMaterial 0 W rfl initial)) true Aj W0 Bc B0 ALo m u e j K returnPaid center reverse used logicalOut before resumed reached →
    (∀ l,used l≤m) →
    (∀ l,center l-Int.ofNat m≤logicalIn.head l∧logicalIn.head l≤center l+Int.ofNat m) →
    (∃ l:Fin k,¬(texActualSignedShiftedCenterMaterial center reverse used l-Int.ofNat m≤logicalOut.head l∧
      logicalOut.head l≤texActualSignedShiftedCenterMaterial center reverse used l+Int.ofNat m)) →
    (∀ z,Bp≤z → z≤Bc-2 → decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (reached.tapeB z)=(1:Fin 2))=decide (z=Bp)) →
    (∀ z,W0≤z → z≤Bc-2 → z≠W0+Int.ofNat (7*m+1) → texEpochRecordLeftRead X.C.hPositive (reached.tapeB z)=decide (z=W0)) →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    (∀ z,z<Aj∨Aj+Int.ofNat (K*m)≤z → reached.tapeA z=before.tapeA z) →
    (∀ z,z<W0 → reached.tapeB z=before.tapeB z) →
    let fitPaid:=texActualLaneClockMaterial (fun l:Fin k=>texOriginalActualFitLanePaid m (used l)) k
    let tested:=run S reached fitPaid
    let flag:=run S tested (m+4)
    fitPaid≤k*(40*m) ∧
    TexActualMovingEarnedFlagChartMaterial
      (lift (texActualR6MovingPostCountdownEntryMaterial 0 W rfl))
      Aj Bp W0 Bc ALo m K u j
      (fun w=>rulerLowBit (unitRulerBits (nav w)))
      (texActualRetainedOriginReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive)
      texEpochSlotOneWindowCap (texEpochRecordLeftRead X.C.hPositive)
      (texEpochLaneGuideRead X.C.D X.C.hPositive)
      (fun w=>decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w=1))
      F (fun w l=>texSharedWindowLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E (stationarySlotOld gr w) l)
      reverse (fun l i=>let z:=texActualOrientedWindowColumnMaterial (center l) m (reverse l) i
        (logicalOut.data l z,decide (z=logicalOut.head l))) before flag ∧
    (∀ z,stationarySlotOld gr (flag.tapeB z)=stationarySlotOld gr (reached.tapeB z)) ∧
    (∀ t≤fitPaid,Work t (wrap reached)=some (wrap (run S reached t),texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 t)) ∧
    (∀ t≤fitPaid,ownsA (run S reached t).headA∧ownsB (run S reached t).headB) ∧
    (∀ t≤m+4,Work t (wrap tested)=some (wrap (run S tested t),texTwoTapeOriginalQuietReports (run S tested) cursor ordinal 0 t)) ∧
    (∀ t≤m+4,ownsA (run S tested t).headA∧ownsB (run S tested t).headB) := by
  intro a b A BSize W pos close Q S lift zero P wrap Work L m u e j Aj W0 H Bc B0 ALo gr F nav initial before resumed reached returnPaid stage usedCap oldFit bad rawHome wholeLeft aRect bRect returnedExt returnedBelow fitPaid tested flag
  obtain ⟨fitCap,flagMode,atA,atB,bit,extA,tile,beforeW,left,sign,wall,right,home,ruler,index,zeroCue,window,rawB,
    fitWork,fitVisits,flagWork,flagVisits⟩:=
    texActualSelectedCompleteFixedMovingFailedFlagWithLocalChartMaterial X hk K source coins ordinal coin cursor latch ownsA ownsB writesA writesB
      s n positive Kroom ordinary A1 Bp center reverse used logicalIn logicalOut childCursor semanticRows actual
      before resumed reached returnPaid stage usedCap oldFit bad rawHome wholeLeft aRect bRect
  have mp:0<m:=Nat.two_pow_pos _
  have lowBound:H≤flag.headB:=by
    rw [atB]
    exact Int.add_le_add_left (Int.ofNat_le.mpr (by omega)) W0
  have highBound:flag.headB≤Bc-1:=by
    rw [atB]
    have saved:W0+Int.ofNat (8*m)≤Bc-1:=(texActualEnlargedMovingSaverIncomingGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect).2.2.2.2.2
    exact (Int.add_le_add_left (Int.ofNat_le.mpr (by omega:7*m+1≤8*m)) W0).trans saved
  exact ⟨fitCap,⟨flagMode,atA,lowBound,highBound,
    (fun z h=>(extA z h).trans (returnedExt z h)),(fun z h=>(beforeW z h).trans (returnedBelow z h)),tile,decide_eq_true bit,
    left,sign,wall,right,home,ruler,index,zeroCue,window⟩,rawB,fitWork,fitVisits,flagWork,flagVisits⟩

end TwoTapes.Physical.Preparation
