module
public import WindowTexActualSelectedCompleteFixedMovingEndingFromFlagChartWithObserversMaterial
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
theorem texActualSelectedCompleteFixedMovingEndingFromLiveHistoryWithObserversMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (fixed:Fin 1) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB:Int → Prop)
    (s n:Nat)(positive:0<s)(Kroom:8≤K)(A1 Bp:Int):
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
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
    let low:=fun w:Fin A=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let home:=texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
    ∀ (mode:Fin Q) (x reached:Configuration Q A BSize)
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
    reached.state=lift (texActualR6MovingPostCountdownEntryMaterial 0 widths rfl) →
    reached.headA=Aj →
    W+Int.ofNat (6*m)≤reached.headB →
    reached.headB≤Bc-1 →
    (∀ z,z<Aj∨Aj+Int.ofNat (K*m)≤z → reached.tapeA z=x.tapeA z) →
    (∀ z,z<W → reached.tapeB z=x.tapeB z) →
    (∀ i<K*m,low (reached.tapeA (Aj+Int.ofNat i))=decide (i=0)∧home (reached.tapeA (Aj+Int.ofNat i))=false) →
    texEpochSlotOneWindowCap (reached.tapeA Aj)=true →
    (∀z,W≤z → z≤Bc-2 → texEpochRecordLeftRead hg (reached.tapeB z)=decide (z=W)) →
    (∀ l:Fin k,texEpochLaneGuideRead D hg (reached.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=reverse l) →
    (∀ i≤6*m,texEpochLaneGuideRead D hg (reached.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) →
    (∀ v,W≤v → v≤Bc-1 → decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (reached.tapeB v)=1)=decide (v=Bc-1)) →
    (∀ v,Bp≤v → v≤Bc-2 → decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (reached.tapeB v)=1)=decide (v=Bp)) →
    (∀ i<u,let w:=reached.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) →
    texSlotCounterValue u (fun i=>F.digit (reached.tapeB (ALo+Int.ofNat i)))=j →
    (∀ l:Fin k,∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-2 → texEpochLaneGuideRead D hg (reached.tapeB v) l.castSucc=false) →
    (∀ l i,i≤6*m → texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (reached.tapeB (W+Int.ofNat i))) l=
      (out.data l (texActualOrientedWindowColumnMaterial (texActualMovingCenterAtMaterial origin reverse used n l) m (reverse l) i),
       decide (texActualOrientedWindowColumnMaterial (texActualMovingCenterAtMaterial origin reverse used n l) m (reverse l) i=out.head l))) →
    let base:=phaseSpliceView (0:Fin 2) reached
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
    (∀ z,low (finish.tapeA z)=low (referenceA z)) ∧
    (∀ t<paid,(run S reached t).state≠returned) ∧
    ∀ t≤paid,
      (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp ((run S reached t).tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (reached.tapeA z))∧
      (∀ z,texActualHeaderDigitObserveMaterial hd hr (texEpochRecordGuidePos hg) ((run S reached t).tapeB z)=
        texActualHeaderDigitObserveMaterial hd hr (texEpochRecordGuidePos hg) (reached.tapeB z)) := by
  intro a b A BSize widths pos close Q S lift zero post returned P wrap Work h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E
    L m u e slots N D0 W Bc B0 ALo j Aj gr F low home mode x reached parent logical out origin reverse used trail referenceA referenceB
    history childCursor rows actual usedCap originBound aRect bRect atMode atA atLow span aExterior bExterior currentNav currentFlag wholeLeft
    signRead wallChart rightChart homeChart ruler index zeroCue window base
    counts d rPaid reset wPaid wall cost bPaid written dPaid decided fPaid hPaid last flagPaid paid finish
  have live:j<slots:=history.live
  have layout:W=D0+Int.ofNat (4*L)+1:=by
    change D0+Int.ofNat (4*L+1)=_
    have h:Int.ofNat (4*L+1)=Int.ofNat (4*L)+1:=(Int.ofNat_add_ofNat _ _).symm
    rw [h,←Int.add_assoc]
  obtain ⟨mp,half,up,uCap,width,far,high,signSmall,allB,allA,homeLease,stageGrant,arith,grantA,_savedGrant⟩:=
    texActualEnlargedMovingEndingGrantsMaterial s k K n positive Kroom live A1 Bp ownsA ownsB writesA writesB aRect bRect
  have mL:m≤L:=by omega
  have sL:s≤L:=Nat.le_of_lt Nat.lt_two_pow_self
  have signBound(l:Fin k):W+Int.ofNat (8*m+1+l.val)≤Bc-2:=by
    have m1:1≤m:=by omega
    have grow:k≤k*m:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left k m1
    have expand:(N+2)*m=k*m+12*m:=by
      change (k+10+2)*m=_
      rw [show k+10+2=k+12 by omega,Nat.add_mul]
    have bound:8*m+1+l.val+2≤(N+2)*m:=by have h:=l.isLt; omega
    have cast:Int.ofNat (8*m+1+l.val+2)≤Int.ofNat ((N+2)*m):=Int.ofNat_le.mpr bound
    change W+Int.ofNat (8*m+1+l.val)≤W+Int.ofNat ((N+2)*m)-2
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at cast ⊢
    omega
  have bpD:Bp≤D0:=Int.le_add_of_nonneg_right (Int.natCast_nonneg s)
  have dW:D0+Int.ofNat (4*L)<W:=by rw [layout]; omega
  have hW:W≤W+Int.ofNat (6*m):=Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
  have near:W≤ALo:=hW.trans far.le
  have aloHi:ALo≤Bc-2:=by
    have nonneg:0≤Int.ofNat (u-1):=Int.natCast_nonneg _
    omega
  have wallBlt:W+Int.ofNat (6*m)≤Bc-1:=by omega
  have stationRoom:D0+Int.ofNat (4*L)<ALo:=dW.trans_le near
  have navChart:=texActualMovingEndingFlagHistoryChartMaterial h0 hp hN hw ha hA b0 hc hb hB hd hh hr hg D E X.blank mode
    A1 Bp D0 W Bc B0 ALo K L m u e n mp Kroom width layout parent logical out origin reverse used trail referenceA referenceB x reached history
    source childCursor rows actual aExterior bExterior currentNav currentFlag
  obtain ⟨navAll,chart,firstShort,cap,flags,short,homeAll,retired,outside,_beforeW,sLeft,station,trailChart,headRange⟩:=navChart
  have bound:(slots)*(K*m)=K*L:=calc
    _=K*(slots*m):=by ac_rfl
    _=_:=congrArg (fun t:Nat=>K*t) width
  have ajLt:Aj<A1+Int.ofNat (K*L):=by
    have mul:j*(K*m)<K*L:=by
      rw [←bound]
      exact Nat.mul_lt_mul_of_pos_right live (Nat.mul_pos (by omega) mp)
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr mul) _
  have firstLt:A1+Int.ofNat (6*m)<A1+Int.ofNat (K*L):=by
    have small:6*m<K*m:=Nat.mul_lt_mul_of_pos_right (by omega) mp
    have big:K*m≤K*L:=Nat.mul_le_mul_left _ mL
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr (small.trans_le big)) _
  have homeNow:∀z,A1≤z → (z≤Aj∨z≤A1+Int.ofNat (6*m)) → home (base.tapeA z)=decide (z=A1):=
    fun z lo hi=>homeAll z lo (hi.elim (fun h=>h.trans_lt ajLt) (fun h=>h.trans_lt firstLt))
  have wLeft:∀l:Fin k,∀z,W≤z → z≤W+Int.ofNat (8*m+1+l.val) → texEpochRecordLeftRead hg (base.tapeB z)=decide (z=W):=
    fun l z lo hi=>wholeLeft z lo (hi.trans (signBound l))
  have wWall:∀z,W≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)):=by
    intro z lo hi
    let i:=(z-W).toNat
    have eq:Int.ofNat i=z-W:=Int.toNat_of_nonneg (by omega)
    have b:Int.ofNat i≤Int.ofNat (6*m):=by omega
    have addr:z=W+Int.ofNat i:=by omega
    change texEpochLaneGuideRead D hg (reached.tapeB z) (Fin.last k)=_
    rw [addr,wallChart i (Int.ofNat_le.mp b)]
    have iff:(i=6*m)↔(W+Int.ofNat i=W+Int.ofNat (6*m)):=by
      constructor
      · intro hit
        exact congrArg (fun t:Nat=>W+Int.ofNat t) hit
      · intro eq
        have hEq:Int.ofNat i=Int.ofNat (6*m):=by omega
        exact Int.ofNat_inj.mp hEq
    exact decide_eq_decide.mpr iff
  have inside:=texActualMovingWritebackInsideFromLiveTrailMaterial parent origin D0 L m slots n mp half width.symm live reverse trail used originBound history.trailCoord usedCap
  have valid:∀l:Fin k,∀i<n,∀t<m,(texEpochIncomingSlotDatum hp E (base.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) l).2=decide (t<used l):=
    fun l i hi t ht=>(retired i hi l t ht).1
  have leaseA:∀i<slots,∀t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)):=fun i hi t ht=>(allA i hi t ht).1
  have leaseB:∀l:Fin k,∀z,D0≤z → z≤W+Int.ofNat (8*m+1+l.val) → ownsB z:=
    fun l z lo hi=>(allB z (bpD.trans lo) (hi.trans (signSmall l))).1
  have bcStep:Bc-2≤Bc-1:=by omega
  have aloTop:ALo≤Bc-1:=aloHi.trans bcStep
  have stationTop:D0+Int.ofNat (4*L)≤Bc-1:=dW.le.trans (near.trans aloTop)
  have grant:∀l:Fin k,∀d≤texOriginalActualEmittedCount (fun _=>used l) n+6*m,writesB (texWindowTemplateBAddress (reverse l) (trail l) d):=
    fun l d hd=> (allB _ (bpD.trans (inside l d hd).1) ((inside l d hd).2.trans stationTop)).2
  have dPos:0≤Int.ofNat (4*L):=Int.natCast_nonneg _
  have bpW:Bp≤W:=bpD.trans (by omega)
  have baseLow:W≤base.headB:=hW.trans atLow
  have rightNow:∀v,base.headB≤v → v≤Bc-1 → decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (base.tapeB v)=1)=decide (v=Bc-1):=
    fun v lo hi=>rightChart v (baseLow.trans lo) hi
  have rightWall:∀v,W+Int.ofNat (6*m)≤v → v≤Bc-1 → decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (base.tapeB v)=1)=decide (v=Bc-1):=
    fun v lo hi=>rightChart v (hW.trans lo) hi
  have leftReset:∀v,W≤v → v≤ALo → texEpochRecordLeftRead hg (base.tapeB v)=decide (v=W):=
    fun v lo hi=>wholeLeft v lo (hi.trans aloHi)
  have park:ownsA base.headA:=by change ownsA reached.headA; rw [atA]; exact grantA.1
  have wallPark:ownsA A1:=by
    have actual:=leaseA 0 (Nat.two_pow_pos _) 0 (Nat.mul_pos (by omega) mp)
    simp only [Nat.zero_mul,Nat.zero_add] at actual
    change ownsA (A1+(0:Int)) at actual
    rw [Int.add_zero] at actual
    exact actual
  have corridor:∀v,base.headB≤v → v≤Bc-1 → ownsB v:=fun v lo hi=>(allB v (bpW.trans (baseLow.trans lo)) hi).1
  have wallLease:∀v,D0≤v → (v≤ALo∨v≤W+Int.ofNat (6*m)) → ownsB v:=
    fun v lo hi=>(allB v (bpD.trans lo) (hi.elim (fun h=>h.trans aloTop) (fun h=>h.trans wallBlt))).1
  have wallGrant:writesB (D0+Int.ofNat (4*L)):=(allB _ (bpD.trans (Int.le_add_of_nonneg_right (Int.natCast_nonneg _))) stationTop).2
  have rightLease:∀v,W+Int.ofNat (6*m)≤v → v≤Bc-1 → ownsB v:=fun v lo hi=>(allB v (bpW.trans (hW.trans lo)) hi).1
  have rightGrant:writesB (W+Int.ofNat (6*m)):=(allB _ (bpW.trans hW) wallBlt).2
  have homeBLease:∀v,Bp≤v → v≤Bc-2 → ownsB v:=fun v lo hi=>(allB v lo (hi.trans bcStep)).1
  have windowNow:∀l i,i≤6*m → texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld gr (base.tapeB (W+Int.ofNat i))) l=
      (out.data l (texActualSignedWindowColumnMaterial (texActualMovingCenterAtMaterial origin reverse used n) reverse m i l),
        decide (texActualSignedWindowColumnMaterial (texActualMovingCenterAtMaterial origin reverse used n) reverse m i l=out.head l)):=window
  have ending:=texActualSelectedCompleteFixedMovingEndingFromFlagChartWithObserversMaterial X hk K source coins fixed ordinal coin cursor latch ownsA ownsB writesA writesB
    reached atMode reverse A1 ALo D0 W Bp Bc u trail L m slots n N s j mp Kroom live layout signRead firstShort used usedCap chart flags short valid cap
    homeNow wLeft sLeft wWall station trailChart inside leaseA homeLease stageGrant leaseB grant near far atA span baseLow mL sL rfl width
    up uCap (by dsimp only [N]; omega) live high rfl layout rightNow rightWall homeChart ruler index leftReset (zeroCue ⟨0,hk⟩)
    park wallPark corridor arith wallLease wallGrant rightLease rightGrant homeBLease parent out origin history.trailCoord stationRoom headRange retired outside windowNow
  obtain ⟨modeOut,headA,headB,work,nozero,visits,stationary,nav,mirror,stationObs,recordLeft,protectedHeld,capPaid,proper,obs⟩:=ending
  exact ⟨modeOut,headA,headB,work,nozero,visits,stationary,nav,mirror,stationObs,recordLeft,protectedHeld,capPaid,
    (fun z=>(congrArg (fun w=>rulerLowBit (unitRulerBits w)) (nav z)).trans (navAll z)),proper,obs⟩

end TwoTapes.Physical.Preparation
