module
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualSelectedCompleteFixedFirstPreFieldsProperAtKnownStopMaterial
public import WindowTexActualSelectedCompleteFixedFirstIngressCallerAndShortAtKnownRawStopMaterial
public import WindowTexActualSelectedCompleteFixedFirstCallerRowsMaterial
public import WindowTexActualFirstAcquiredCallerResetSeedMaterial
public import WindowTexActualFirstResetStationaryEndpointFromRawCustodyMaterial
public import WindowTexActualFirstReturnCue79ParentLeasesMaterial
public import WindowTexOriginalActualNestedFrameSpace
public import WindowTexLiteralAllocatorScaleCost
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- One actual chosen measured first-decision tail on the once-chosen
finite alphabet and fixed full controller. Named S/P avoid expanding
the entire previous selected telescope. No new physical run assumed. -/
theorem texActualSelectedCompleteFixedFirstCausalInletAtKnownStopMaterial {k g K:Nat}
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
    let _readyMode:=lift (texActualR6MovingFirstReadyModeMaterial 0 W)
    let _target:=lift (if 1+1=2^texShortScale s then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W)
    ∀ (start:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q (10*BSize^5+1) 1 k g))
      (TexTwoTapeOriginalWord A BSize) (OriginalPaperParallelAction k (Fin g)))
      (pack:TexActualSelectedFirstCueParentPacketMaterial X.C.pPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA
        X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E (⟨0,hk⟩:Fin k) X.blank
        S P source coins epochStart price row s K (k+10) A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode ownsA ownsB writesA writesB)
      (parent:Configuration Q A BSize) (coin:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))),
    start=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) parent (0:Fin 1) ordinal coin cursor latch →
    let zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let entry:=lift (texActualR6PreparedModeMaterial 0 W)
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let high:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide:0<2) w)))
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K (k+10+15)
      A1 Bp parent logical ordinal cursor ownsA ownsB writesA writesB →
    let hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)):=Nat.mul_pos (Nat.mul_pos X.B.hb (by decide)) (by decide)
    let rawFull:=texActualSelectedFullStartupRawTable X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive
      X.B.hB X.B.hd X.B.hr hs X.B.hinner
      (texFixedActualOriginalPrepared116Material X.A.ha X.A.hA X.C.pPositive X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr hs X.B.hinner) (k+10) K
    let oldFull:=texActualSelectedOuterStartupTable X.C.hPositive rawFull
    let allocatorStop:=texActualSelectedCompleteFixedAllocatorStopChoiceMaterial k K
    ∀ observed:Nat,
    let rawSeed:=texActualSelectedFullStartupOuterSeed (k+10) K (phaseSpliceView (0:Fin 116) parent)
    (∀t<observed,(run oldFull rawSeed t).state≠allocatorStop) →
    (run oldFull rawSeed observed).state=allocatorStop →
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let scale:=texShortScale s
    let Dp:=Bp+Int.ofNat s
    let Bc:=Dp+Int.ofNat (4*L+1+(k+10+2)*m)
    let B0:=Dp+Int.ofNat (4*L+1+((k+10+1)*m-1))
    let preCut:=(observed+1)+(K*L+((if K%2=0 then 1 else m)+1))+
      ((1+((k+10+2)*(m+m)+4*(L+L))+(s+1))+1)
    let center:=fun _ : Fin k=>2*L
    let stageLen:=((Bc-2)-Bp).toNat+1
    let stageCut:=(1+(4*m+2))+((4*m+1)+((Bc-2-Bp).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let stagePaid:=stageLen+(stageCut+(List.ofFn bill).sum)
    let aTime:=((Bc-1)-Dp).toNat+1+1
    let pTime:=(s+1)+(e+(e+e))+s
    let branchPaid:=if e=0 then aTime+11+2 else pTime+aTime+(e+(e+e)+2+e)+(n+(n+n+(e+e)))
    let ingressPaid:=stagePaid+1+branchPaid
    pack.startupPaid=preCut → pack.ingressPaid=ingressPaid → pack.reached=run S parent preCut →
    (∀z,z<Bc-1→ stationarySlotOld (texEpochRecordGuidePos X.C.hPositive) (pack.reset.tapeB z)=stationarySlotOld (texEpochRecordGuidePos X.C.hPositive) (pack.reached.tapeB z)) →
    let Aobs:=texActualRootSelectedDeepAReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let Bobs:=texActualHeaderDigitObserveMaterial X.B.hd X.B.hr (texEpochRecordGuidePos X.C.hPositive)
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A BSize)=>match w with
      | some (.inl x)=>some (Aobs x)
      | _=>none
    let observe:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive
    let prePaid:=pack.startupPaid+pack.ingressPaid
    TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA A1 Bc e K (k+10+15) prePaid pack.childPaid pack.resetPaid
      parent pack.child pack.finish (0:Fin 1) pack.virt ordinal coin cursor pack.ord pack.co pack.cur latch pack.lat logical pack.logicalOut pack.childRows ownsA ownsB →
    let resumed:=run S pack.finish 2
    let wrap:=fun c:Configuration Q A BSize=>texActualNonrootPhysicalWrap (u:=10*BSize^5+1) c pack.virt pack.ord pack.co pack.cur pack.lat
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    (∀t≤prePaid,(∀z,Aobs ((run S parent t).tapeA z)=Aobs (parent.tapeA z)) ∧
      ∀i<s,Bobs ((run S parent t).tapeB (Bp+Int.ofNat i))=Bobs (parent.tapeB (Bp+Int.ofNat i))) ∧
    (∀t<prePaid,(run S parent t).state≠returned) ∧
    pack.child.headB=Bc ∧
    resumed.state=lift (texActualR6FirstResetModeMaterial 0 W 0) ∧ resumed.headB=B0+Int.ofNat (m+1) ∧
    (∀i≤2,ownsB (resumed.headB-Int.ofNat i)) ∧
    (∀i<K*m,ownsA (resumed.headA+Int.ofNat i)∧writesA (resumed.headA+Int.ofNat i)) ∧
    (∀i<m,ownsB (B0+Int.ofNat i)) ∧
    (∀i<m,let bits:=texActualFirstReturnSelectedBShortBitsMaterial X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr X.C.hPositive (resumed.tapeB (B0+Int.ofNat i))
      rulerLowBit bits=decide (i=0)∧rulerHighBit bits=decide (i+1=m)) ∧
    (∃ priorRows,Work (prePaid+(pack.childPaid+2)) start=some (wrap resumed,priorRows)) ∧
    (∀i≤4*L,observe (some (.inr (pack.reset.tapeB (Dp+Int.ofNat i))))=observe (some (.inr (parent.tapeB (Dp+Int.ofNat i))))) ∧
    A1≤A1 ∧ A1+Int.ofNat (K*m)≤A1+Int.ofNat (K*L) ∧
    Bp<Bc-1 ∧ Bc+Int.ofNat ((k+10+15)*m)≤Bp+Int.ofNat ((k+10+15)*L) ∧
    (∀ i<s,Bp+Int.ofNat i<Bc) ∧ Dp+Int.ofNat (4*L)<Bc-2-Int.ofNat (scale-1) ∧
    cursor=epochStart+(row*arity s+0)*m :=by
  intro a b A BSize W pos close Q S P raw base U V read marked recordLeft lift returned cueMode _readyMode _target start pack parent coin latch startEq
    zero entry token first last high input hs rawFull oldFull allocatorStop observed rawSeed firstOld hitOld
    L e m scale Dp Bc B0 preCut center stageLen stageCut n bill stagePaid aTime pTime branchPaid ingressPaid
    startupDate ingressDate reachedEq rawHold Aobs Bobs permanentA observe prePaid acquired resumed wrap Work
  have preEq:prePaid=preCut+ingressPaid:=by dsimp [prePaid]; rw [startupDate,ingressDate]
  have preObs:=texActualSelectedCompleteFixedFirstPreFieldsProperAtKnownStopMaterial X hk source coins s epochStart row positive Kroom A1 Bp
    logical ordinal coin cursor latch ownsA ownsB writesA writesB parent input observed firstOld hitOld
  have childObs:=texActualSelectedCompleteFixedFirstIngressCallerAndShortAtKnownRawStopMaterial X hk source coins s epochStart row positive Kroom A1 Bp
    logical ordinal coin cursor latch ownsA ownsB writesA writesB parent input observed firstOld hitOld
  have childEq:pack.child=run S parent prePaid:=acquired.1
  have childKnown:pack.child=run S parent (preCut+ingressPaid):=childEq.trans (congrArg (run S parent) preEq)
  have childAuth:texActualLaneGuideCallerCode (texEpochRecordGuidePos X.C.hPositive) (pack.child.tapeB (Bc-1))=1:=by rw [childKnown]; exact childObs.1
  have childPose:pack.child.headB=Bc:=by rw [childKnown]; exact childObs.2.1
  have childShort:∀i<m,let bits:=texActualFirstReturnSelectedBShortBitsMaterial X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr X.C.hPositive (pack.child.tapeB (B0+Int.ofNat i))
      rulerLowBit bits=decide (i=0)∧rulerHighBit bits=decide (i+1=m) :=by
    rw [childKnown]
    exact childObs.2.2
  have aRect:=input.2.2.2.2.2.2.2.1
  have bRect:=input.2.2.2.2.2.2.2.2
  obtain ⟨mp,fit,_ebound,sBound,bPose,_,stationRoom,_,approach,shortB,_,_,_,_,_,_,_,_⟩:=
    texActualFirstReturnCue79ParentLeasesMaterial s (k+10) K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  have bPoseTyped : Bc=B0+Int.ofNat (m+1):=bPose
  have stationRoomTyped : Dp+Int.ofNat (4*L+1)≤Bc-2:=stationRoom
  have bBelow (i:Nat)(hi:i<m):B0+Int.ofNat i<Bc:=by
    rw [bPoseTyped]
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega : i<m+1)) _
  have rows:=texActualSelectedCompleteFixedFirstCallerRowsMaterial X hk K
  have seed:=texActualFirstAcquiredCallerResetSeedMaterial S P source coins read marked permanentA returned
    (lift (texActualR6PeekModeMaterial 0 W)) (lift (texActualR6FirstResetModeMaterial 0 W 0))
    (texActualLaneGuideCallerCode (texEpochRecordGuidePos X.C.hPositive))
    (texActualFirstReturnSelectedBShortBitsMaterial X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr X.C.hPositive)
    rows.1 rows.2 A1 Bc B0 e K (k+10+15) prePaid pack.childPaid pack.resetPaid parent pack.child pack.finish
    (0:Fin 1) pack.virt ordinal coin cursor pack.ord pack.co pack.cur latch pack.lat logical pack.logicalOut pack.childRows ownsA ownsB
    acquired pack.returnState pack.returnB childAuth bBelow childShort
  obtain ⟨atReset,homeA,homeB,short⟩:=seed
  have resetApproach (i:Nat)(hi:i≤2):ownsB (resumed.headB-Int.ofNat i):=by rw [homeB]; exact approach i hi
  have resetLeaseA (i:Nat)(hi:i<K*m):ownsA (resumed.headA+Int.ofNat i)∧writesA (resumed.headA+Int.ofNat i):=by
    rw [homeA]
    exact aRect _ (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)))
      (Int.add_lt_add_left (Int.ofNat_lt.mpr (hi.trans_le (Nat.mul_le_mul_left K fit))) _)
  have slices:=acquired.2.2.2
  have pre:=acquired.2.1 prePaid le_rfl
  let childWrap:=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) pack.child (0:Fin 1) ordinal coin cursor latch
  have preWork:Work prePaid start=some (childWrap,texTwoTapeOriginalQuietReports (run S parent) cursor ordinal 0 prePaid) :=by
    rw [startEq]
    rw [←childEq] at pre
    exact pre
  have both:=slices.2.2.2.2.2.2.2.1 2 le_rfl
  have prior:=texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins prePaid (pack.childPaid+2)
    start childWrap (wrap resumed) (texTwoTapeOriginalQuietReports (run S parent) cursor ordinal 0 prePaid)
    (pack.childRows++texTwoTapeOriginalQuietReports (run S pack.finish) pack.cur pack.ord 0 2) preWork both
  have reachedStation:∀z,observe (some (.inr (pack.reached.tapeB z)))=observe (some (.inr (parent.tapeB z))):=by
    rw [reachedEq]
    exact preObs.2.2.2
  have sepCaller:Dp+Int.ofNat (4*L)<Bc-1:=by
    have h : Dp+Int.ofNat (4*L)<Dp+Int.ofNat (4*L+1):=Int.add_lt_add_left (Int.ofNat_lt.mpr (Nat.lt_succ_self _)) Dp
    have less : Bc-2<Bc-1 := by omega
    exact h.trans (stationRoomTyped.trans_lt less)
  have resetStation:=texActualFirstResetStationaryEndpointFromRawCustodyMaterial X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive
    parent pack.reached pack.reset Dp (Bc-1) L sepCaller reachedStation rawHold
  have schedule:=texActualPhysicalShortScaleMatchesScheduleMaterial s
  obtain ⟨_,_,width,_⟩:=texActualStrictChildScaleAndDateMaterial s row 0 epochStart positive
  have widthEq:L=arity s*m:=by
    change 2^s=arity s*2^e
    rw [show e=s-decrement s from schedule.2.1]
    exact width.symm
  have slots:2≤arity s:=by
    have bound:1≤decrement s:=decrement_at_least (by omega) (by omega)
    change 2^1≤2^decrement s
    exact Nat.pow_le_pow_right (by decide:0<2) bound
  have space:=texOriginalActualNestedFrameSpace A1 Bp Bc A1 s L m (arity s) 0 K (k+10) mp slots widthEq sBound (by omega) Kroom rfl (by simp)
  have two:2*m≤L:=by rw [widthEq]; exact Nat.mul_le_mul_right _ slots
  have up:0<scale:=by change 0<min s (2+s.log2/5); exact Nat.lt_min.mpr ⟨positive,by omega⟩
  have uBound:scale≤2*m:=(texLiteralAllocatorWidthTimesSlots s).2
  have header:s+1≤L:=Nat.succ_le_of_lt Nat.lt_two_pow_self
  have separation:=texActualFirstStationaryIntervalSeparatedMaterial Bp k K s scale m L hk mp up uBound two header
  have headerBelow (i:Nat)(hi:i<s):Bp+Int.ofNat i<Bc:=by
    have lt : Bp+Int.ofNat i<Dp := Int.add_lt_add_left (Int.ofNat_lt.mpr hi) Bp
    have low : Dp≤Dp+Int.ofNat (4*L+1) := Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    have cap : Bc-2≤Bc := by omega
    exact lt.trans_le (low.trans (stationRoomTyped.trans cap))
  have sourceAt:cursor=epochStart+(row*arity s+0)*m:=by
    have d:cursor=epochStart+row*L:=input.2.2.2.2.1
    rw [widthEq] at d
    simpa only [Nat.add_zero,Nat.mul_assoc] using d
  refine ⟨?_,?_,childPose,atReset,homeB.trans bPose,resetApproach,resetLeaseA,shortB,short,⟨_,prior⟩,resetStation,
    space.1,space.2.1,space.2.2.1,space.2.2.2.1,headerBelow,separation.2,sourceAt⟩
  · intro t ht
    exact ⟨preObs.1 t (ht.trans_eq preEq),preObs.2.1 t (ht.trans_eq preEq)⟩
  · intro t ht
    exact preObs.2.2.1 t ((Nat.le_of_lt ht).trans_eq preEq)

end TwoTapes.Physical.Preparation
