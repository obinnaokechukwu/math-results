module
public import WindowTexActualSelectedCompleteFixedMovingEndingObservedPacketMaterial
public import WindowTexActualSelectedCompleteFixedMovingFailedEarnedFlagPacketMaterial
public import WindowTexActualSelectedCompleteFixedMovingFailedPrefixObservedFromReturnedMaterial
public import WindowTexActualSelectedCompleteFixedMovingFailedScanAfterEarnedPostMaterial
public import WindowTexActualObservedPaidSegmentMaterial
public import WindowTexActualSelectedCompleteFixedMovingFailedFlagWithLocalChartMaterial
public import WindowTexActualSelectedCompleteFixedFailedScanFromActualPostChartMaterial
public import WindowTexActualMovingEndingFlagShortHeaderShelfMaterial
public import WindowTexActualMovingEndingPostPhysicalFieldsMaterial
public import WindowTexActualSelectedCompleteFixedMovingLastFlagFromReachedMaterial
public import WindowTexActualRunWorkPrefixJoinMaterial
public import WindowTexActualMovingEndingFlagHistoryChartMaterial
public import WindowTexActualMovingEndingFlagLocalTransportMaterial
public import WindowTexActualEnlargedMovingEndingGrantsMaterial
public import WindowTexActualMovingWritebackInsideFromLiveTrailMaterial
public import WindowTexActualSelectedCompleteFixedMovingPostFromReachedWithVisitsMaterial
public import WindowTexActualMovingEndingPaidCapFromClocksMaterial
public import WindowTexActualMovingWritebackPaidTariffMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual selected fixed controller ending from only its true attained countdown flag chart. Measured physical post pieces, source stationary lane words, all paid visits, raw controls and ending bill are derived together on the same physical path. -/
theorem texActualSelectedCompleteFixedMovingFailedTailObservedPacketMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB:Int → Prop)
    (s n:Nat)(positive:0<s)(Kroom:8≤K)(ordinary:1+n+1<2^texShortScale s)(A1 Bp:Int):
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let b:=UnitRulerB X.base
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let BSize:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b
    let widths:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let Q:=0+texActualR6CoreExtraMaterial widths+texActualEpochGlobalExtraMaterial pos.count close.count+1
    let S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial widths) pos.count close.count
    let _zero:=lift (texActualR6ZeroModeMaterial 0 widths)
    let _post:=texActualR6ConcreteMovingPostBanksMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
    let returned:=lift (texActualR6ReturnedModeMaterial 0 widths)
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let wrap (x:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) x (0:Fin 1) ordinal coin cursor latch
    let _Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let h0:=X.A.ha0
    let hN:=X.A.hN
    let hw:=X.A.hw
    let ha:=X.A.ha
    let hA:=X.A.hA
    let b0:=X.B.h0
    let hc:=X.B.hc
    let hb:=X.B.hb
    let hp:=X.C.pPositive
    let hB:=X.B.hB
    let hd:=X.B.hd
    let hh:=X.B.hh
    let hr:=X.B.hr
    let hg:=X.C.hPositive
    let D:=X.C.D
    let E:=X.C.E
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let e:=texShortExponent s
    let slots:=2^u
    let N:=k+10
    let D0:=Bp+Int.ofNat s
    let W:=D0+Int.ofNat (4*L+1)
    let Bc:=W+Int.ofNat ((N+2)*m)
    let B0:=W+Int.ofNat (((N+1)*m)-1)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let j:=1+n
    let Aj:=A1+Int.ofNat (j*(K*m))
    let gr:=texEpochRecordGuidePos hg
    let _F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
    let _low:=fun w:Fin A=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let _home:=texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
    let initial:Fin (texActualDetectorAllFitCount k):=⟨0,Nat.mul_pos (by decide:0<90) (Nat.succ_pos (k-1))⟩
    let maxA:=A1+Int.ofNat (slots*(K*m)-1)
    let liveMode:=lift (texActualR6CoreModeMaterial 0 widths 4 ⟨0,by change 0<10; decide⟩)
    ∀ (mode:Fin Q) (x resumed reached:Configuration Q A BSize)(returnPaid:Nat)
      (parent logical out:TexActualVirtualRecordMaterial k g)
      (origin:Fin k → Int) (reverse:Fin k → Bool) (used:Fin k → Nat) (trail:Fin k → Int)
      (allocated:Configuration Q A BSize)(referenceB:Int→Fin BSize)
      (history:TexActualMovingLiveHistoryFullReferenceMaterial h0 hp hN hw ha hA b0 hc hb hB hd hh hr hg D E X.blank mode
        A1 Bp D0 W Bc B0 ALo K L m u e n parent logical origin reverse used trail allocated.tapeA referenceB x)
      (childCursor:Nat)(rows:List (Fin k → Fin g)),
    texActualVirtualRun source m childCursor logical=some (out,rows) →
    (∀ l,used l≤m) →
    (∀ l,parent.head l-Int.ofNat m≤origin l∧origin l≤parent.head l+Int.ofNat m) →
    (∀ l,let center:=texActualMovingCenterAtMaterial origin reverse used n l;
      center-Int.ofNat m≤logical.head l∧logical.head l≤center+Int.ofNat m) →
    (∃ l:Fin k,¬(texActualSignedShiftedCenterMaterial (texActualMovingCenterAtMaterial origin reverse used n) reverse used l-Int.ofNat m≤out.head l∧
      out.head l≤texActualSignedShiftedCenterMaterial (texActualMovingCenterAtMaterial origin reverse used n) reverse used l+Int.ofNat m)) →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((N+15)*L) → ownsB z∧writesB z) →
    TexActualMovingReturnedPhysicalStageMaterial h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E X.blank
      (lift (texActualR6MovingFitModeMaterial 0 widths rfl initial)) true Aj W Bc B0 ALo m u e j K returnPaid
      (texActualMovingCenterAtMaterial origin reverse used n) reverse used out x resumed reached →
    (∀ z,z<Aj∨Aj+Int.ofNat (K*m)≤z → reached.tapeA z=x.tapeA z) →
    (∀ z,z<W → reached.tapeB z=x.tapeB z) →
    (∀ z,Bp≤z → z≤Bc-2 → decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (reached.tapeB z)=1)=decide (z=Bp)) →
    (∀ z,W≤z → z≤Bc-2 → z≠W+Int.ofNat (7*m+1) → texEpochRecordLeftRead hg (reached.tapeB z)=decide (z=W)) →
    (∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (referenceB (Bp+Int.ofNat i))))=decide (i+1=s)) →
    (∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr (referenceB (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true∧unaryShortShelfFirst w=decide (i=0)∧unaryShortShelfLast w=decide (i+1=e)) →
    let fitPaid:=texActualLaneClockMaterial (fun l:Fin k=>texOriginalActualFitLanePaid m (used l)) k
    let tested:=run S reached fitPaid
    let flag:=run S tested (m+4)
    let base:=phaseSpliceView (0:Fin 2) flag
    let counts:=fun (l:Fin k) (_:Nat)=>used l
    let d:=((Bc-1)-base.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)
    let rPaid:=d+u+u+(j*(2*u+1+K*m)+2*u)
    let reset:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base rPaid
    let wPaid:=(reset.headB-W).toNat+1+1+1+1+(6*m+1)
    let _wall:=texActualConcreteMovingPostWallReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base rPaid W m
    let cost:=fun l:Fin k=>texOriginalActualMovingWritebackLanePaid l.val m K L n A1 D0 W (trail l) (reverse l) (counts l)
    let bPaid:=texActualLaneClockMaterial cost k
    let written:=texActualConcreteMovingPostWritebackReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base rPaid A1 D0 W trail L K m n reverse counts
    let dPaid:=1+(((Bc-1)-written.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u)+(((Bc-2)-written.headB).toNat+1+1)
    let decided:=texActualConcreteMovingPostDecisionReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base rPaid A1 D0 W Bc ALo trail L K m n u reverse counts
    let fPaid:=((Bc-1)-decided.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)
    let hPaid:=s+4*L+1+6*m+1
    let last:=j+1=2^u
    let _flagPaid:=if last then 1 else m+4
    let paid:=rPaid+wPaid+bPaid+dPaid+(if last then hPaid else fPaid)
    let postOut:=run S flag paid
    let scanPaid:=(u+u)+(j*(1+(4*u+3+K*m))+1)
    let middle:=run S postOut scanPaid
    let scanTail:=((Bc-1)-ALo).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u+(1+K*m)
    let total:=fitPaid+(m+4)+paid+(scanPaid+scanTail)
    let finish:=run S reached total
    finish.state=liveMode ∧ finish.headA=A1+Int.ofNat ((j+1)*(K*m)) ∧ finish.headB=ALo ∧
    TexActualObservedPaidSegmentMaterial S (originalPaperPreDriver P) source coins wrap
      (texActualMovingStageNavReadMaterial hN hw ha hA hp) (texActualHeaderDigitObserveMaterial hd hr gr) returned ownsA ownsB reached total
      (((texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 fitPaid++
       texTwoTapeOriginalQuietReports (run S tested) cursor ordinal 0 (m+4))++
       texTwoTapeOriginalQuietReports (run S flag) cursor ordinal 0 paid)++
       (texTwoTapeOriginalQuietReports (run S postOut) cursor ordinal 0 scanPaid++
        texTwoTapeOriginalQuietReports (run S middle) cursor ordinal 0 scanTail)) ∧
    (∀ i≤4*L,∀ l:Fin k,let z:=texActualFixedRecordCoordinate parent L i l
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld gr (finish.tapeB (D0+Int.ofNat i))) l=
        (out.data l z,decide (z=out.head l))) ∧
    (∀ i≤4*L,texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp b0 hc hb hB hd hh hr hg (some (.inr (finish.tapeB (D0+Int.ofNat i))))=
      texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp b0 hc hb hB hd hh hr hg (some (.inr (x.tapeB (D0+Int.ofNat i))))) ∧
    (∀ i≤4*L,texEpochRecordLeftRead hg (finish.tapeB (D0+Int.ofNat i))=decide (i=0)) ∧
    fitPaid≤k*(40*m) ∧ (m+4)+paid≤(5*N+4*K+86+k*(102+3*K+2*k))*L ∧
    scanPaid≤2*u+slots*((K+12)*m)+1 ∧
    TexActualLatePhysicalChartMaterial h0 hN hw ha hA hp hg b0 hc hb hB hd hr liveMode returned allocated A1 maxA Bp Bc B0 ALo s e K m u (j+1) finish := by
  intro a b A BSize widths pos close Q S lift zero post returned P wrap Work h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E
    L m u e slots N D0 W Bc B0 ALo j Aj gr F low home initial maxA liveMode mode x resumed reached returnPaid parent logical out origin reverse used trail allocated referenceB
    history childCursor rows actual usedCap originBound oldFit failure aRect bRect stage returnedExtA returnedBelowW rawHome wholeLeft headerRef shelfRef
    fitPaid tested flag base counts d rPaid reset wPaid wall cost bPaid written dPaid decided fPaid hPaid last flagPaid paid postOut scanPaid middle scanTail total finish
  have notLast:¬1+n+1=2^texShortScale s:=by omega
  have live:1+n<2^texShortScale s:=history.live
  obtain ⟨fitCap,earned,rawB,_fitWork,_fitVisits,_flagWork,_flagVisits⟩:=
    texActualSelectedCompleteFixedMovingFailedEarnedFlagPacketMaterial X hk K source coins ordinal coin cursor latch ownsA ownsB writesA writesB
      s n positive Kroom ordinary A1 Bp (texActualMovingCenterAtMaterial origin reverse used n) reverse used logical out childCursor rows actual
      x resumed reached returnPaid stage usedCap oldFit failure rawHome wholeLeft aRect bRect returnedExtA returnedBelowW
  obtain ⟨_fitCap,_testedMode,prefixObs⟩:=
    texActualSelectedCompleteFixedMovingFailedPrefixObservedFromReturnedMaterial X hk K source coins s j positive Kroom live A1 Bp used
      (texActualMovingCenterAtMaterial origin reverse used n) reverse logical out childCursor rows actual ordinal coin cursor latch ownsA ownsB writesA writesB
      x resumed reached returnPaid stage usedCap oldFit aRect bRect failure
  obtain ⟨postMode,postA,postB,postObs,station,nav,mirror,stationObs,leftRecord,protectedHeld,capPaid,_navAll⟩:=
    texActualSelectedCompleteFixedMovingEndingObservedPacketMaterial X hk K source coins (0:Fin 1) ordinal coin cursor latch ownsA ownsB writesA writesB
      s n positive Kroom A1 Bp mode x flag parent logical out origin reverse used trail allocated.tapeA referenceB history childCursor rows actual usedCap originBound aRect bRect earned
  have localNotLast:¬last:=notLast
  change postOut.state=(if last then returned else lift (texActualR6MovingFailedClearModeMaterial 0 widths)) at postMode
  have postModeReal:=postMode.trans (ite_eq_right localNotLast)
  change postOut.headB=(if last then Bp else ALo) at postB
  have postBReal:=postB.trans (ite_eq_right localNotLast)
  obtain ⟨scanMode,scanA,scanB,scanObs,stationRaw,scanCap,lateChart⟩:=
    texActualSelectedCompleteFixedMovingFailedScanAfterEarnedPostMaterial X hk K source coins ordinal coin cursor latch ownsA ownsB writesA writesB
      s n positive Kroom ordinary A1 Bp mode x resumed reached returnPaid parent logical out origin reverse used trail allocated referenceB history childCursor rows actual
      aRect bRect stage headerRef shelfRef flag postOut earned rawB postModeReal postA postBReal nav mirror protectedHeld
  let Aobs:=texActualMovingStageNavReadMaterial hN hw ha hA hp
  let Bobs:=texActualHeaderDigitObserveMaterial hd hr gr
  have midEq:run S reached (fitPaid+(m+4))=flag:=texActualMovingRunAddMaterial S reached fitPaid (m+4)
  have postEq:run S reached (fitPaid+(m+4)+paid)=postOut:=by rw [texActualMovingRunAddMaterial,midEq]
  have finishEq:finish=run S postOut (scanPaid+scanTail):=by
    change run S reached ((fitPaid+(m+4)+paid)+(scanPaid+scanTail))=_
    rw [texActualMovingRunAddMaterial,postEq]
  have next:TexActualObservedPaidSegmentMaterial S (originalPaperPreDriver P) source coins wrap Aobs Bobs returned ownsA ownsB
      (run S reached (fitPaid+(m+4))) paid (texTwoTapeOriginalQuietReports (run S flag) cursor ordinal 0 paid):=by
    rw [midEq]
    exact postObs
  have first:=texActualObservedPaidSegmentAppendMaterial S (originalPaperPreDriver P) source coins wrap Aobs Bobs returned ownsA ownsB
    reached (fitPaid+(m+4)) paid _ _ prefixObs next
  have lastSegment:TexActualObservedPaidSegmentMaterial S (originalPaperPreDriver P) source coins wrap Aobs Bobs returned ownsA ownsB
      (run S reached (fitPaid+(m+4)+paid)) (scanPaid+scanTail)
      (texTwoTapeOriginalQuietReports (run S postOut) cursor ordinal 0 scanPaid++
       texTwoTapeOriginalQuietReports (run S middle) cursor ordinal 0 scanTail):=by
    rw [postEq]
    exact scanObs
  have full:=texActualObservedPaidSegmentAppendMaterial S (originalPaperPreDriver P) source coins wrap Aobs Bobs returned ownsA ownsB
    reached (fitPaid+(m+4)+paid) (scanPaid+scanTail) _ _ first lastSegment
  change (if last then 1 else m+4)+paid≤(5*N+4*K+86+k*(102+3*K+2*k))*L at capPaid
  have capPaidReal:(m+4)+paid≤(5*N+4*K+86+k*(102+3*K+2*k))*L:=calc
    (m+4)+paid=(if last then 1 else m+4)+paid:=congrArg (fun t:Nat=>t+paid) (ite_eq_right localNotLast).symm
    _≤_:=capPaid
  refine ⟨?_,?_,?_,full,?_,?_,?_,fitCap,capPaidReal,scanCap,?_⟩
  · rw [finishEq]; exact scanMode
  · rw [finishEq]; exact scanA
  · rw [finishEq]; exact scanB
  · intro i hi l
    rw [finishEq,stationRaw i hi]
    exact station i hi l
  · intro i hi
    rw [finishEq,stationRaw i hi]
    have eq:=stationObs i hi
    change texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp b0 hc hb hB hd hh hr hg (some (.inr (postOut.tapeB (D0+Int.ofNat i))))=
      texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp b0 hc hb hB hd hh hr hg (some (.inr (flag.tapeB (D0+Int.ofNat i)))) at eq
    have h:D0+Int.ofNat i<W:=by
      change D0+Int.ofNat i<D0+Int.ofNat (4*L+1)
      exact Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) _
    rw [eq,earned.beforeW _ h]
  · intro i hi
    rw [finishEq,stationRaw i hi]
    exact leftRecord i hi
  · rw [finishEq]; exact lateChart

end TwoTapes.Physical.Preparation
