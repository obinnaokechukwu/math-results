module
public import WindowTexActualSelectedCompleteFixedMovingEndingObservedPacketMaterial
public import WindowTexActualSelectedCompleteFixedMovingLastEarnedFlagPacketMaterial
public import WindowTexActualSelectedCompleteFixedMovingLastFlagObservedSegmentMaterial
public import WindowTexActualSelectedCompleteFixedMovingLastFlagFromReturnedStageMaterial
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
theorem texActualSelectedCompleteFixedMovingLastTailObservedPacketMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (fixed:Fin 1) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB:Int → Prop)
    (s n:Nat)(positive:0<s)(Kroom:8≤K)(lastSlot:1+n+1=2^texShortScale s)(A1 Bp:Int):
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
    let wrap (x:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) x fixed ordinal coin cursor latch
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
    let _slots:=2^u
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
    ∀ (mode:Fin Q) (x resumed reached:Configuration Q A BSize)(returnPaid:Nat)
      (parent logical out:TexActualVirtualRecordMaterial k g)
      (origin:Fin k → Int) (reverse:Fin k → Bool) (used:Fin k → Nat) (trail:Fin k → Int)
      (referenceA:Int → Fin A)(referenceB:Int → Fin BSize)
      (_history:TexActualMovingLiveHistoryFullReferenceMaterial h0 hp hN hw ha hA b0 hc hb hB hd hh hr hg D E X.blank mode
        A1 Bp D0 W Bc B0 ALo K L m u e n parent logical origin reverse used trail referenceA referenceB x)
      (childCursor:Nat)(rows:List (Fin k → Fin g)),
    texActualVirtualRun source m childCursor logical=some (out,rows) →
    (∀ l,used l≤m) →
    (∀ l,parent.head l-Int.ofNat m≤origin l∧origin l≤parent.head l+Int.ofNat m) →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((N+15)*L) → ownsB z∧writesB z) →
    TexActualMovingReturnedPhysicalStageMaterial h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E X.blank
      (lift (texActualR6MovingLastEntryMaterial 0 widths rfl)) false Aj W Bc B0 ALo m u e j K returnPaid
      (texActualMovingCenterAtMaterial origin reverse used n) reverse used out x resumed reached →
    (∀ z,z<Aj∨Aj+Int.ofNat (K*m)≤z → reached.tapeA z=x.tapeA z) →
    (∀ z,z<W → reached.tapeB z=x.tapeB z) →
    (∀ z,Bp≤z → z≤Bc-2 → decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (reached.tapeB z)=1)=decide (z=Bp)) →
    (∀ z,W≤z → z≤Bc-2 → texEpochRecordLeftRead hg (reached.tapeB z)=decide (z=W)) →
    let flag:=run S reached 1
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
    let finish:=run S reached (1+paid)
    finish.state=returned ∧ finish.headA=A1 ∧ finish.headB=Bp ∧
    TexActualObservedPaidSegmentMaterial S (originalPaperPreDriver P) source coins wrap
      (texActualMovingStageNavReadMaterial hN hw ha hA hp) (texActualHeaderDigitObserveMaterial hd hr gr) returned ownsA ownsB reached (1+paid)
      (texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 1++
       texTwoTapeOriginalQuietReports (run S flag) cursor ordinal 0 paid) ∧
    (∀ i≤4*L,∀ l:Fin k,let z:=texActualFixedRecordCoordinate parent L i l
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld gr (finish.tapeB (D0+Int.ofNat i))) l=
        (out.data l z,decide (z=out.head l))) ∧
    (∀ i≤4*L,texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp b0 hc hb hB hd hh hr hg (some (.inr (finish.tapeB (D0+Int.ofNat i))))=
      texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp b0 hc hb hB hd hh hr hg (some (.inr (x.tapeB (D0+Int.ofNat i))))) ∧
    (∀ i≤4*L,texEpochRecordLeftRead hg (finish.tapeB (D0+Int.ofNat i))=decide (i=0)) ∧
    1+paid≤(5*N+4*K+86+k*(102+3*K+2*k))*L := by
  intro a b A BSize widths pos close Q S lift zero post returned P wrap Work h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E
    L m u e slots N D0 W Bc B0 ALo j Aj gr F low home mode x resumed reached returnPaid parent logical out origin reverse used trail referenceA referenceB
    history childCursor rows actual usedCap originBound aRect bRect stage returnedExtA returnedBelowW rawHome wholeLeft
    flag base counts d rPaid reset wPaid wall cost bPaid written dPaid decided fPaid hPaid last flagPaid paid finish
  obtain ⟨earned,_rawB,_flagWork,_flagVisits⟩:=
    texActualSelectedCompleteFixedMovingLastEarnedFlagPacketMaterial X hk K source coins fixed ordinal coin cursor latch ownsA ownsB writesA writesB
      s n positive Kroom lastSlot A1 Bp (texActualMovingCenterAtMaterial origin reverse used n) reverse used out x resumed reached returnPaid
      stage rawHome wholeLeft aRect bRect returnedExtA returnedBelowW
  have live:1+n<2^texShortScale s:=history.live
  obtain ⟨mp,_half,_up,_uCap,_width,far,high,_sign,allB,_allA,_homeLease,_stageGrant,_arith,grantA,_savedGrant⟩:=
    texActualEnlargedMovingEndingGrantsMaterial s k K n positive Kroom live A1 Bp ownsA ownsB writesA writesB aRect bRect
  have hW:W≤W+Int.ofNat (6*m):=Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
  have Wbp:Bp≤W:=by
    change Bp≤Bp+Int.ofNat s+Int.ofNat (4*L+1)
    exact (Int.le_add_of_nonneg_right (Int.natCast_nonneg s)).trans (Int.le_add_of_nonneg_right (Int.natCast_nonneg _))
  have nonneg:0≤Int.ofNat (u-1):=Int.natCast_nonneg _
  have wallBound:W+Int.ofNat (6*m)≤Bc-1:=by
    change W+Int.ofNat (6*m)<ALo at far
    change ALo+Int.ofNat (u-1)=Bc-2 at high
    omega
  have HLease:ownsB reached.headB:=by
    rw [stage.poseB]
    exact (allB _ (Wbp.trans hW) wallBound).1
  have first:=texActualSelectedCompleteFixedMovingLastFlagObservedSegmentMaterial X hk K source coins fixed ordinal coin cursor latch ownsA ownsB writesA
    reached Aj stage.modeRead stage.poseA grantA HLease
  obtain ⟨postMode,postA,postB,post,station,_nav,_mirror,stationObs,leftRecord,_protected,capPaid,_navAll⟩:=
    texActualSelectedCompleteFixedMovingEndingObservedPacketMaterial X hk K source coins fixed ordinal coin cursor latch ownsA ownsB writesA writesB
      s n positive Kroom A1 Bp mode x flag parent logical out origin reverse used trail referenceA referenceB history childCursor rows actual usedCap originBound aRect bRect earned
  have joined:=texActualObservedPaidSegmentAppendMaterial S (originalPaperPreDriver P) source coins wrap
    (texActualMovingStageNavReadMaterial hN hw ha hA hp) (texActualHeaderDigitObserveMaterial hd hr gr) returned ownsA ownsB reached 1 paid _ _ first post
  have finishEq:finish=run S flag paid:=texActualMovingRunAddMaterial S reached 1 paid
  refine ⟨?_,?_,?_,joined,?_,?_,?_,?_⟩
  · rw [finishEq]
    change (run S flag paid).state=(if last then returned else lift (texActualR6MovingFailedClearModeMaterial 0 widths)) at postMode
    exact postMode.trans (ite_eq_left (show last from lastSlot))
  · rw [finishEq]; exact postA
  · rw [finishEq]
    change (run S flag paid).headB=(if last then Bp else ALo) at postB
    exact postB.trans (ite_eq_left (show last from lastSlot))
  · rw [finishEq]; exact station
  · intro i hi
    have h:D0+Int.ofNat i<W:=by
      change D0+Int.ofNat i<D0+Int.ofNat (4*L+1)
      exact Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) _
    have eq:=stationObs i hi
    change texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp b0 hc hb hB hd hh hr hg (some (.inr ((run S flag paid).tapeB (D0+Int.ofNat i))))=
      texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp b0 hc hb hB hd hh hr hg (some (.inr (flag.tapeB (D0+Int.ofNat i)))) at eq
    rw [finishEq,eq,earned.beforeW (D0+Int.ofNat i) h]
  · rw [finishEq]; exact leftRecord
  · change (if last then 1 else m+4)+paid≤(5*N+4*K+86+k*(102+3*K+2*k))*L at capPaid
    calc
      1+paid=(if last then 1 else m+4)+paid:=congrArg (fun t:Nat=>t+paid) (ite_eq_left (show last from lastSlot)).symm
      _≤_:=capPaid

end TwoTapes.Physical.Preparation
