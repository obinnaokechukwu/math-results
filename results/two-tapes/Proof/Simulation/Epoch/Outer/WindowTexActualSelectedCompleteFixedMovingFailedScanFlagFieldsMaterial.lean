module
public import WindowTexActualSelectedCompleteFixedMovingEndingFromLiveHistoryWithObserversMaterial
public import WindowTexActualSelectedCompleteFixedMovingFailedFlagWithLocalChartMaterial
public import WindowTexActualMovingFailedScanFlagFieldsGenericMaterial
public import WindowTexActualMovingFailedScanFlagGeometryMaterial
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
theorem texActualSelectedCompleteFixedMovingFailedScanFlagFieldsMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB:Int → Prop)
    (s n:Nat)(_positive:0<s)(Kroom:8≤K)(_ordinary:1+n+1<2^texShortScale s)(A1 Bp:Int):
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
    let _S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial widths) pos.count close.count
    let _zero:=lift (texActualR6ZeroModeMaterial 0 widths)
    let _post:=texActualR6ConcreteMovingPostBanksMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
    let _returned:=lift (texActualR6ReturnedModeMaterial 0 widths)
    let _P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let _wrap (x:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) x (0:Fin 1) ordinal coin cursor latch
    let _Work:=texUnitOriginalRunWork (originalPaperPreDriver _P) source coins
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
    let _liveMode:=lift (texActualR6CoreModeMaterial 0 widths 4 ⟨0,by change 0<10; decide⟩)
    ∀ (mode:Fin Q) (x resumed reached:Configuration Q A BSize)(returnPaid:Nat)
      (parent logical out:TexActualVirtualRecordMaterial k g)
      (origin:Fin k → Int) (reverse:Fin k → Bool) (used:Fin k → Nat) (trail:Fin k → Int)
      (allocated:Configuration Q A BSize)(referenceB:Int→Fin BSize)
      (_history:TexActualMovingLiveHistoryFullReferenceMaterial h0 hp hN hw ha hA b0 hc hb hB hd hh hr hg D E X.blank mode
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
    ∀ (flag:Configuration Q A BSize),
    TexActualMovingEarnedFlagChartMaterial (lift (texActualR6MovingPostCountdownEntryMaterial 0 widths rfl)) Aj Bp W Bc ALo m K u j
      low home texEpochSlotOneWindowCap (texEpochRecordLeftRead hg) (texEpochLaneGuideRead D hg)
      (fun w=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=1))
      F (fun w l=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w) l)
      reverse (fun l i=>let z:=texActualOrientedWindowColumnMaterial (texActualMovingCenterAtMaterial origin reverse used n l) m (reverse l) i
        (out.data l z,decide (z=out.head l))) x flag →
    (∀ z,stationarySlotOld gr (flag.tapeB z)=stationarySlotOld gr (reached.tapeB z)) →
    (∀ z,low (flag.tapeA z)=low (allocated.tapeA z)) ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (flag.tapeA (A1+Int.ofNat i))=decide (i=6*m)) ∧
    (∀ i≤n,texEpochSlotOneWindowCap (flag.tapeA (A1+Int.ofNat ((1+i)*(K*m))))=decide (i=n)) ∧
    (∀ z,A1≤z → z≤maxA → home (flag.tapeA z)=decide (z=A1)) ∧
    (∀ i<m,let w:=texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr (flag.tapeB (B0+Int.ofNat i)));
      rulerLowBit (unitRulerBits w)=decide (i=0)∧rulerHighBit (unitRulerBits w)=decide (i+1=m)) ∧
    (∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (flag.tapeB (Bp+Int.ofNat i))))=decide (i+1=s)) ∧
    (∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr (flag.tapeB (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true∧unaryShortShelfFirst w=decide (i=0)∧unaryShortShelfLast w=decide (i+1=e)) := by
  intro a b A BSize widths pos close Q S lift zero post returned P wrap Work h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E
    L m u e slots N D0 W Bc B0 ALo j Aj gr F low home initial maxA liveMode mode x resumed reached returnPaid parent logical out origin reverse used trail allocated referenceB
    history childCursor rows actual aRect bRect stage headerRef shelfRef
    flag earned rawB
  obtain ⟨mp,width,layout,aTop,shortRoom,headerRoom,scale⟩:=
    texActualMovingFailedScanFlagGeometryMaterial s k K Kroom A1 Bp
  have extA0:=earned.exteriorA
  have below:=earned.beforeW
  have tile:=earned.tile
  have current:=earned.flagNow
  exact texActualMovingFailedScanFlagFieldsGenericMaterial h0 hp hN hw ha hA b0 hc hb hB hd hh hr hg D E X.blank mode
    A1 Bp D0 W Bc B0 ALo K L m u e n mp Kroom width layout s maxA aTop shortRoom headerRoom scale
    parent logical out origin reverse used trail allocated.tapeA referenceB x resumed reached flag history
    (lift (texActualR6MovingFitModeMaterial 0 widths rfl initial)) returnPaid stage source childCursor rows actual
    extA0 below tile current rawB headerRef shelfRef

end TwoTapes.Physical.Preparation
