module
public import WindowTexActualSelectedCompleteFixedMovingEndingFromLiveHistoryWithObserversMaterial
public import WindowTexActualSelectedCompleteFixedMovingFailedFlagWithLocalChartMaterial
public import WindowTexActualSelectedCompleteFixedFailedScanObservedSegmentMaterial
public import WindowTexActualSelectedCompleteFixedMovingFailedScanFlagFieldsMaterial
public import WindowTexActualMovingEarnedFlagChartMaterial
public import WindowTexActualObservedPaidSegmentMaterial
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
theorem texActualSelectedCompleteFixedMovingFailedScanAfterEarnedPostMaterial {k g:Nat}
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
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
    let low:=fun w:Fin A=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let home:=texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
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
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((N+15)*L) → ownsB z∧writesB z) →
    TexActualMovingReturnedPhysicalStageMaterial h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E X.blank
      (lift (texActualR6MovingFitModeMaterial 0 widths rfl initial)) true Aj W Bc B0 ALo m u e j K returnPaid
      (texActualMovingCenterAtMaterial origin reverse used n) reverse used out x resumed reached →
    (∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (referenceB (Bp+Int.ofNat i))))=decide (i+1=s)) →
    (∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr (referenceB (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true∧unaryShortShelfFirst w=decide (i=0)∧unaryShortShelfLast w=decide (i+1=e)) →
    ∀ (flag postOut:Configuration Q A BSize),
    TexActualMovingEarnedFlagChartMaterial (lift (texActualR6MovingPostCountdownEntryMaterial 0 widths rfl)) Aj Bp W Bc ALo m K u j
      low home texEpochSlotOneWindowCap (texEpochRecordLeftRead hg) (texEpochLaneGuideRead D hg)
      (fun w=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=1))
      F (fun w l=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w) l)
      reverse (fun l i=>let z:=texActualOrientedWindowColumnMaterial (texActualMovingCenterAtMaterial origin reverse used n l) m (reverse l) i
        (out.data l z,decide (z=out.head l))) x flag →
    (∀ z,stationarySlotOld gr (flag.tapeB z)=stationarySlotOld gr (reached.tapeB z)) →
    postOut.state=lift (texActualR6MovingFailedClearModeMaterial 0 widths) →
    postOut.headA=A1 → postOut.headB=ALo →
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (postOut.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (flag.tapeA z)) →
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (postOut.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (flag.tapeB z))) →
    (∀ z,texEpochIncomingSlotProtected hp (postOut.tapeA z)=texEpochIncomingSlotProtected hp (flag.tapeA z)) →
    let scanPaid:=(u+u)+(j*(1+(4*u+3+K*m))+1)
    let middle:=run S postOut scanPaid
    let scanTail:=((Bc-1)-ALo).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u+(1+K*m)
    let final:=run S postOut (scanPaid+scanTail)
    final.state=liveMode ∧ final.headA=A1+Int.ofNat ((j+1)*(K*m)) ∧ final.headB=ALo ∧
    TexActualObservedPaidSegmentMaterial S (originalPaperPreDriver P) source coins wrap
      (texActualMovingStageNavReadMaterial hN hw ha hA hp) (texActualHeaderDigitObserveMaterial hd hr gr) returned ownsA ownsB postOut (scanPaid+scanTail)
      (texTwoTapeOriginalQuietReports (run S postOut) cursor ordinal 0 scanPaid++
       texTwoTapeOriginalQuietReports (run S middle) cursor ordinal 0 scanTail) ∧
    (∀ i≤4*L,final.tapeB (D0+Int.ofNat i)=postOut.tapeB (D0+Int.ofNat i)) ∧
    scanPaid≤2*u+slots*((K+12)*m)+1 ∧
    TexActualLatePhysicalChartMaterial h0 hN hw ha hA hp hg b0 hc hb hB hd hr liveMode returned allocated A1 maxA Bp Bc B0 ALo s e K m u (j+1) final := by
  intro a b A BSize widths pos close Q S lift zero post returned P wrap Work h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E
    L m u e slots N D0 W Bc B0 ALo j Aj gr F low home initial maxA liveMode mode x resumed reached returnPaid parent logical out origin reverse used trail allocated referenceB
    history childCursor rows actual aRect bRect stage headerRef shelfRef
    flag postOut earned rawB postMode postA postB nav mirror protectedHeld scanPaid middle scanTail final
  have live:1+n<2^texShortScale s:=history.live
  obtain ⟨mp,_half,_up,_uCap,width,far,high,_sign,_allB,_allA,_homeLease,_stageGrant,_arith,_grantA,_savedGrant⟩:=
    texActualEnlargedMovingEndingGrantsMaterial s k K n positive Kroom live A1 Bp ownsA ownsB writesA writesB aRect bRect
  obtain ⟨flagLow,cap,flags,flagHome,flagShort,flagHeader,flagShelf⟩:=
    texActualSelectedCompleteFixedMovingFailedScanFlagFieldsMaterial X hk K source coins ordinal coin cursor latch ownsA ownsB writesA writesB
      s n positive Kroom ordinary A1 Bp mode x resumed reached returnPaid parent logical out origin reverse used trail allocated referenceB history childCursor rows actual
      aRect bRect stage headerRef shelfRef flag earned rawB
  have midLow:=earned.headLow
  have midHi:=earned.headHigh
  have right:=earned.rightNow
  have homeChart:=earned.homeNow
  have ruler:=earned.rulerNow
  have index:=earned.indexNow
  have bpW:Bp<W:=by
    have p:Int.ofNat 0<Int.ofNat (4*L+1):=Int.ofNat_lt.mpr (Nat.zero_lt_succ _)
    change (0:Int)<Int.ofNat (4*L+1) at p
    have zero:0≤Int.ofNat s:=Int.natCast_nonneg _
    change Bp<Bp+Int.ofNat s+Int.ofNat (4*L+1)
    omega
  have wRoom:W≤Bc-1:=by
    have h:W≤W+Int.ofNat (6*m):=Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
    exact (h.trans midLow).trans midHi
  obtain ⟨postLow,postHome,postShort,postGuide,postHeader,postShelf,postRuler,_postIndex⟩:=
    texActualMovingEndingPostPhysicalFieldsMaterial h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg A1 maxA Bp W Bc B0 ALo
      s e m u j bpW wRoom allocated flag postOut nav mirror flagLow flagHome flagShort right homeChart flagHeader flagShelf ruler index
  obtain ⟨scanCap,scanMode,scanA,scanB,_scanEcho,_scanOld,scanOutside,_scanWork,_scanFence,_scanVisits,lateChart,scanObs⟩:=
    texActualSelectedCompleteFixedFailedScanObservedSegmentMaterial X hk K source coins (0:Fin 1) ordinal coin cursor latch ownsA ownsB writesA writesB
      s n positive Kroom ordinary A1 Bp allocated postOut flag.tapeA postMode postA postB aRect bRect history.referenceLow
      cap flags protectedHeld postLow postHome postShort postGuide postHeader postShelf postRuler
  change W+Int.ofNat (6*m)<ALo at far
  have stationRaw(i:Nat)(hi:i≤4*L):final.tapeB (D0+Int.ofNat i)=postOut.tapeB (D0+Int.ofNat i):=by
    apply scanOutside
    intro d _hd
    have h:D0+Int.ofNat i<W:=by
      change D0+Int.ofNat i<D0+Int.ofNat (4*L+1)
      exact Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) _
    have hw:W≤W+Int.ofNat (6*m):=Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
    have lower:ALo≤ALo+Int.ofNat d:=Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
    exact ne_of_lt (h.trans_le (hw.trans (far.le.trans lower)))
  exact ⟨scanMode,scanA,scanB,scanObs,stationRaw,scanCap,lateChart⟩

end TwoTapes.Physical.Preparation
