module
public import WindowTexActualSelectedCompleteFixedMovingEndingFromFlagChartMaterial
public import WindowTexActualSelectedCompleteFixedMovingPostFromReachedObserversMaterial
public import WindowTexActualSelectedCompleteFixedMovingPostFromReachedWithVisitsMaterial
public import WindowTexActualMovingEndingPaidCapFromClocksMaterial
public import WindowTexActualMovingWritebackPaidTariffMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual selected fixed controller ending from only its true attained countdown flag chart. Measured physical post pieces, source stationary lane words, all paid visits, raw controls and ending bill are derived together on the same physical path. -/
theorem texActualSelectedCompleteFixedMovingEndingFromFlagChartWithObserversMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (fixed:Fin 1) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB:Int→Prop) :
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
    let zero:=lift (texActualR6ZeroModeMaterial 0 widths)
    let _post:=texActualR6ConcreteMovingPostBanksMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
    let returned:=lift (texActualR6ReturnedModeMaterial 0 widths)
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let wrap (x:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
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
    ∀ (reached:Configuration Q A BSize),reached.state=lift (texActualR6MovingPostCountdownEntryMaterial 0 widths rfl) →
    let base:=phaseSpliceView (0:Fin 2) reached
    ∀ (reverse:Fin k→Bool)
    (A1 ALo D0 W Bp Bc : Int) (u:Nat) (trail:Fin k → Int) (L m slots n N s j : Nat)
    (_mp:0<m) (_Kp:8≤K) (_stopLive:1+n<slots)
    (_layout:W=D0+Int.ofNat (4*L)+1)
    (_signRead:∀lane:Fin k,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat (8*m+1+lane.val))) (Fin.last k)=reverse lane)
    (_firstShort:∀i<m,let w:=base.tapeA (A1+Int.ofNat i); rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m))
    (used:Fin k → Nat) (_usedCap:∀ l,used l≤m)
    (_chart:TexActualMovingPostParentLowChartMaterial A1 slots K m
      (fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))) base)
    (_flags:∀i≤n,texEpochSlotOneWindowCap (base.tapeA (A1+Int.ofNat ((1+i)*(K*m))))=decide (i=n))
    (_short:∀i<n,∀t<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
      (base.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)))=decide (t+1=m))
    (_valid:∀lane:Fin k,∀i<n,∀t<m,(texEpochIncomingSlotDatum hp E (base.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).2=decide (t<used lane))
    (_cap:∀i≤6*m,texEpochSlotOneWindowCap (base.tapeA (A1+Int.ofNat i))=decide (i=6*m))
    (_home:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) →
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (base.tapeA z)=decide (z=A1))
    (_wLeft:∀lane:Fin k,∀z,W≤z → z≤W+Int.ofNat (8*m+1+lane.val) → texEpochRecordLeftRead hg (base.tapeB z)=decide (z=W))
    (_sLeft:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochRecordLeftRead hg (base.tapeB z)=decide (z=D0))
    (_wWall:∀z,W≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (_station:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=D0+Int.ofNat (4*L)))
    (_trailChart:∀lane:Fin k,∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (base.tapeB z) lane.castSucc=decide (z=trail lane))
    (_inside:∀lane:Fin k,∀d≤texOriginalActualEmittedCount (fun _=>used lane) n+6*m,D0≤texWindowTemplateBAddress (reverse lane) (trail lane) d∧
      texWindowTemplateBAddress (reverse lane) (trail lane) d≤D0+Int.ofNat (4*L))
    (_leaseA:∀i<slots,∀t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (_homeLease:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) → ownsA z)
    (_stageGrant:∀i≤6*m,writesA (A1+Int.ofNat i))
    (_leaseB:∀lane:Fin k,∀z,D0≤z → z≤W+Int.ofNat (8*m+1+lane.val) → ownsB z)
    (_grant:∀lane:Fin k,∀d≤texOriginalActualEmittedCount (fun _=>used lane) n+6*m,writesB (texWindowTemplateBAddress (reverse lane) (trail lane) d))
    (_near:W≤ALo) (_arithAway:W+Int.ofNat (6*m)<ALo)
    (_atA:base.headA=A1+Int.ofNat (j*(K*m))) (_span:base.headB≤Bc-1)
    (_baseLow:W≤base.headB) (_mL:m≤L) (_sL:s≤L) (_slotsEq:slots=2^u) (_width:2^u*m=L)
    (_up:0<u) (_uCap:u≤2*m) (_np:10≤N) (_jLive:j<slots) (_high:ALo+Int.ofNat (u-1)=Bc-2)
    (_layoutBc:Bc=W+Int.ofNat ((N+2)*m)) (_layoutHome:W=Bp+Int.ofNat s+Int.ofNat (4*L)+1)
    (_rightChart:∀ v,base.headB≤v → v≤Bc-1 → decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (base.tapeB v)=1)=decide (v=Bc-1))
    (_rightWall:∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-1 → decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (base.tapeB v)=1)=decide (v=Bc-1))
    (_homeChart:∀ v,Bp≤v → v≤Bc-2 → decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (base.tapeB v)=1)=decide (v=Bp))
    (_ruler:let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
      ∀ i<u,let w:=base.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u))
    (_index:let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
      texSlotCounterValue u (fun i=>F.digit (base.tapeB (ALo+Int.ofNat i)))=j)
    (_leftReset:∀ v,W≤v → v≤ALo → texEpochRecordLeftRead hg (base.tapeB v)=decide (v=W))
    (_zeroCue:∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-2 → texEpochLaneGuideRead D hg (base.tapeB v) (Fin.castSucc (⟨0,hk⟩:Fin k))=false)
    (_park:ownsA base.headA) (_wallPark:ownsA A1)
    (_corridor:∀ v,base.headB≤v → v≤Bc-1 → ownsB v)
    (_arith:∀ i<u,ownsB (ALo+Int.ofNat i)∧writesB (ALo+Int.ofNat i))
    (_wallLease:∀ v,D0≤v → (v≤ALo∨v≤W+Int.ofNat (6*m)) → ownsB v)
    (_wallGrant:writesB (D0+Int.ofNat (4*L)))
    (_rightLease:∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-1 → ownsB v)
    (_rightGrant:writesB (W+Int.ofNat (6*m)))
    (_homeBLease:∀ v,Bp≤v → v≤Bc-2 → ownsB v)
    (parent out:TexActualVirtualRecordMaterial k g)
    (origin:Fin k → Int)
    (_trailCoordinate:∀ l,parent.head l+(trail l-D0)-Int.ofNat (2*L)=texActualSignedWindowColumnMaterial origin reverse m 0 l)
    (_stationRoom:D0+Int.ofNat (4*L)<ALo)
    (_headRange:∀ l,let center:=texActualMovingCenterAtMaterial origin reverse used n
      center l-Int.ofNat (2*m)≤out.head l∧out.head l≤center l+Int.ofNat (2*m))
    (_retired:TexActualMovingRetiredPayloadMaterial (texEpochIncomingSlotDatum hp E) A1 K m n origin reverse used out base.tapeA)
    (_outside:TexActualMovingStationaryOutsideCoveredMaterial
      (fun w l=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) l)
      D0 L m n parent origin reverse used out base.tapeB)
    (_window:∀ l i,i≤6*m →
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB (W+Int.ofNat i))) l=
      (out.data l (texActualSignedWindowColumnMaterial (texActualMovingCenterAtMaterial origin reverse used n) reverse m i l),
        decide (texActualSignedWindowColumnMaterial (texActualMovingCenterAtMaterial origin reverse used n) reverse m i l=out.head l))),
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
    let flagPaid:=if last then 1 else m+4
    let paid:=rPaid+wPaid+bPaid+dPaid+(if last then hPaid else fPaid)
    let finish:=run S reached paid
    finish.state=(if last then lift (texActualR6ReturnedModeMaterial 0 widths) else lift (texActualR6MovingFailedClearModeMaterial 0 widths)) ∧
    finish.headA=A1 ∧ finish.headB=(if last then Bp else ALo) ∧
    (∀ t≤paid,Work t (wrap reached)=some (wrap (run S reached t),texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 t)) ∧
    (∀ t<paid,(run S reached t).state≠zero) ∧
    (∀ t≤paid,ownsA (run S reached t).headA∧ownsB (run S reached t).headB) ∧
    (∀ i≤4*L,∀ l:Fin k,let z:=texActualFixedRecordCoordinate parent L i l
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (finish.tapeB (D0+Int.ofNat i))) l=
        (out.data l z,decide (z=out.head l))) ∧
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (finish.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (base.tapeA z)) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (finish.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB z))) ∧
    (∀ i≤4*L,texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp b0 hc hb hB hd hh hr hg (some (.inr (finish.tapeB (D0+Int.ofNat i))))=
      texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp b0 hc hb hB hd hh hr hg (some (.inr (base.tapeB (D0+Int.ofNat i))))) ∧
    (∀ i≤4*L,texEpochRecordLeftRead hg (finish.tapeB (D0+Int.ofNat i))=decide (i=0)) ∧
    (∀ z,texEpochIncomingSlotProtected hp (finish.tapeA z)=texEpochIncomingSlotProtected hp (base.tapeA z)) ∧
    flagPaid+paid≤(5*N+4*K+86+k*(102+3*K+2*k))*L ∧
    (∀ t<paid,(run S reached t).state≠returned) ∧
    ∀ t≤paid,
      (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp ((run S reached t).tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (reached.tapeA z))∧
      (∀ z,texActualHeaderDigitObserveMaterial hd hr (texEpochRecordGuidePos hg) ((run S reached t).tapeB z)=
        texActualHeaderDigitObserveMaterial hd hr (texEpochRecordGuidePos hg) (reached.tapeB z)) := by
  intro a b A BSize widths pos close Q S lift zero post returned P wrap Work h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E
    reached mode base reverse A1 ALo D0 W Bp Bc u trail L m slots n N s j mp Kp stopLive layout signRead firstShort used usedCap chart flags short valid cap
    home wLeft sLeft wWall station trailChart inside leaseA homeLease stageGrant leaseB grant near arithAway atA span baseLow mL sL slotsEq width
    up uCap np jLive high layoutBc layoutHome rightChart rightWall homeChart ruler index leftReset zeroCue park wallPark corridor arith wallLease wallGrant
    rightLease rightGrant homeBLease parent out origin trailCoordinate stationRoom headRange retired outside window
    counts d rPaid reset wPaid wall cost bPaid written dPaid decided fPaid hPaid last flagPaid paid finish
  obtain ⟨four,homes,stationChart,dCap,rVisits,wVisits,bVisits,dVisits,nav,mirror,stationObs,recordLeft,protectedHeld,wallClock,failedClock⟩:=
    texActualMovingPostFromCurrentFlagChartMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E reverse base
      A1 ALo D0 W Bp Bc u trail L K m slots n N s j mp Kp stopLive layout signRead firstShort used usedCap chart flags short valid cap home
      wLeft sLeft wWall station trailChart inside ownsA ownsB writesA writesB leaseA homeLease stageGrant leaseB grant near arithAway rfl atA span
      up uCap np jLive high layoutBc layoutHome rightChart rightWall homeChart ruler index leftReset zeroCue park wallPark corridor arith wallLease wallGrant
      rightLease rightGrant homeBLease parent out origin trailCoordinate stationRoom headRange retired outside window
  have mounted:=texActualSelectedCompleteFixedMovingPostFromReachedWithVisitsMaterial X hk K source coins fixed ordinal coin cursor latch ownsA ownsB
    reached rPaid wPaid bPaid dPaid fPaid hPaid A1 ALo Bp j u mode four homes rVisits wVisits bVisits dVisits
  have tapeA:finish.tapeA=decided.tapeA:=by
    change (run S reached paid).tapeA=_
    rw [mounted.1]
    split <;> rfl
  have tapeB:finish.tapeB=decided.tapeB:=by
    change (run S reached paid).tapeB=_
    rw [mounted.1]
    split <;> rfl
  have allFields:=texActualSelectedCompleteFixedMovingPostFromReachedObserversMaterial X hk K ownsA ownsB
    reached rPaid wPaid bPaid dPaid fPaid hPaid A1 ALo Bp j u mode four homes rVisits wVisits bVisits dVisits
  have paidCap:bPaid≤k*((102+3*K+2*k)*L):=
    texActualMovingWritebackAllLanePaidCapMaterial k m K L n A1 D0 W trail reverse counts mp mL
      (by rw [←width,←slotsEq]; exact Nat.mul_le_mul_right _ stopLive.le) layout inside
  have jBound:j<2^u:=slotsEq ▸ jLive
  refine ⟨?_,?_,?_,mounted.2.1,mounted.2.2.1,mounted.2.2.2,?_,?_,?_,?_,?_,?_,?_,allFields.1,allFields.2⟩
  · change (run S reached paid).state=_
    rw [mounted.1]
    split <;> rfl
  · change (run S reached paid).headA=_
    rw [mounted.1]
    split <;> rfl
  · change (run S reached paid).headB=_
    rw [mounted.1]
    split <;> rfl
  · rw [tapeB]; exact stationChart
  · rw [tapeA]; exact nav
  · rw [tapeB]; exact mirror
  · rw [tapeB]; exact stationObs
  · rw [tapeB]; exact recordLeft
  · rw [tapeA]; exact protectedHeld
  · exact texActualMovingEndingPaidCapFromClocksMaterial k N K s L m u j rPaid wPaid bPaid dPaid fPaid hPaid W Bc ALo base.headB
      mp mL up uCap sL width jBound layoutBc high baseLow span near rfl wallClock failedClock rfl paidCap dCap

end TwoTapes.Physical.Preparation
