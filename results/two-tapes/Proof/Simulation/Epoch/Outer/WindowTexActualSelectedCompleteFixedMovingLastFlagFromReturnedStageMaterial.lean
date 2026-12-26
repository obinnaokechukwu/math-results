module
public import WindowTexActualSelectedCompleteFixedMovingLastFlagFromReachedMaterial
public import WindowTexActualMovingEndingFlagLocalTransportMaterial
public import WindowTexActualEnlargedMovingEndingGrantsMaterial
public import WindowTexOriginalActualRetireSavedAndFlag

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The genuine true-last local flag writes one outer A bit and pays precisely one tick. The selected fixed S mounts that exact original bank without a saved retirement. -/
theorem texActualSelectedCompleteFixedMovingLastFlagFromReturnedStageMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (fixed:Fin 1) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB:Int → Prop)
    (s n:Nat)(positive:0<s)(Kroom:8≤K)(last:1+n+1=2^texShortScale s)(A1 Bp:Int)
    (center:Fin k → Int)(reverse:Fin k → Bool)(used:Fin k → Nat)(logicalOut:TexActualVirtualRecordMaterial k g):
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
    let post:=texActualR6ConcreteMovingPostBanksMaterial hk X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E
    let bank:=texActualR6PostBankDescriptorMaterial (q:=0) W rfl post (2:Fin 9)
    let _output:=fun i=>lift (texActualR6MovingPostSubRetagMaterial 0 W bank.off bank.room bank.exit i)
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let wrap (x:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let e:=texShortExponent s
    let j:=1+n
    let Aj:=A1+Int.ofNat (j*(K*m))
    let W0:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let H:=W0+Int.ofNat (6*m)
    let Bc:=W0+Int.ofNat ((k+10+2)*m)
    let B0:=W0+Int.ofNat (((k+10+1)*m)-1)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let gr:=texEpochRecordGuidePos X.C.hPositive
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr)
    let nav:=texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    ∀ (before resumed reached:Configuration Q A BSize)(returnPaid:Nat),
    TexActualMovingReturnedPhysicalStageMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
      (lift (texActualR6MovingLastEntryMaterial 0 W rfl)) false Aj W0 Bc B0 ALo m u e j K returnPaid center reverse used logicalOut before resumed reached →
    (∀ z,Bp≤z → z≤Bc-2 → decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (reached.tapeB z)=(1:Fin 2))=decide (z=Bp)) →
    (∀ z,W0≤z → z≤Bc-2 → texEpochRecordLeftRead X.C.hPositive (reached.tapeB z)=decide (z=W0)) →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    let flag:=run S reached 1
    flag.state=lift (texActualR6MovingPostCountdownEntryMaterial 0 W rfl) ∧ flag.headA=Aj ∧ flag.headB=H ∧
    stationarySlotPayload (by decide:0<2) (flag.tapeA Aj)=1 ∧
    (∀ z,z<Aj∨Aj+Int.ofNat (K*m)≤z → flag.tapeA z=reached.tapeA z) ∧
    (∀ i<K*m,rulerLowBit (unitRulerBits (nav (flag.tapeA (Aj+Int.ofNat i))))=decide (i=0)∧
      texActualRetainedOriginReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive (flag.tapeA (Aj+Int.ofNat i))=false) ∧
    (∀ z,z<W0 → flag.tapeB z=reached.tapeB z) ∧
    (∀ z,W0≤z → z≤Bc-2 → texEpochRecordLeftRead X.C.hPositive (flag.tapeB z)=decide (z=W0)) ∧
    (∀ l,texEpochLaneGuideRead X.C.D X.C.hPositive (flag.tapeB (W0+Int.ofNat (8*m+1+l.val))) (Fin.last k)=reverse l) ∧
    (∀ i≤6*m,texEpochLaneGuideRead X.C.D X.C.hPositive (flag.tapeB (W0+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) ∧
    (∀ z,W0≤z → z≤Bc-1 → decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (flag.tapeB z)=(1:Fin 2))=decide (z=Bc-1)) ∧
    (∀ z,Bp≤z → z≤Bc-2 → decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (flag.tapeB z)=(1:Fin 2))=decide (z=Bp)) ∧
    (∀ i<u,let w:=flag.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (flag.tapeB (ALo+Int.ofNat i)))=j ∧
    (∀ l:Fin k,∀ z,H≤z → z≤Bc-2 → texEpochLaneGuideRead X.C.D X.C.hPositive (flag.tapeB z) l.castSucc=false) ∧
    (∀ l i,i≤6*m → texSharedWindowLaneWord X.C.pPositive X.B.hd X.B.hh X.B.hr X.C.E (stationarySlotOld gr (flag.tapeB (W0+Int.ofNat i))) l=
      (logicalOut.data l (texActualOrientedWindowColumnMaterial (center l) m (reverse l) i),
       decide (texActualOrientedWindowColumnMaterial (center l) m (reverse l) i=logicalOut.head l))) ∧
    (∀ z,stationarySlotOld gr (flag.tapeB z)=stationarySlotOld gr (reached.tapeB z)) ∧
    (∀ t≤1,Work t (wrap reached)=some (wrap (run S reached t),texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 t)) ∧
    (∀ t≤1,ownsA (run S reached t).headA∧ownsB (run S reached t).headB) := by
  intro a b A BSize W pos close Q S lift zero post bank output P wrap Work L m u e j Aj W0 H Bc B0 ALo gr F nav before resumed reached returnPaid stage rawHome wholeLeft aRect bRect flag
  have live:1+n<2^texShortScale s:=by omega
  obtain ⟨mp,_half,_up,_uCap,_width,far,high,signRoom,allB,_allA,_homeLease,_stageGrant,_arith,grantA,_savedGrant⟩:=
    texActualEnlargedMovingEndingGrantsMaterial s k K n positive Kroom live A1 Bp ownsA ownsB writesA writesB aRect bRect
  have Hlease:ownsB reached.headB:=by
    rw [stage.poseB]
    have start:Bp≤W0:=by
      change Bp≤Bp+Int.ofNat s+Int.ofNat (4*L+1)
      exact (Int.le_add_of_nonneg_right (Int.natCast_nonneg s)).trans (Int.le_add_of_nonneg_right (Int.natCast_nonneg _))
    have hW:W0≤H:=Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
    have nonneg:0≤Int.ofNat (u-1):=Int.natCast_nonneg _
    have top:H≤Bc-1:=by
      change W0+Int.ofNat (6*m)<ALo at far
      change ALo+Int.ofNat (u-1)=Bc-2 at high
      omega
    exact (allB _ (start.trans hW) top).1
  obtain ⟨modeF,headA,headB,echo,bit,oldA,offA,work,visits⟩:=
    texActualSelectedCompleteFixedMovingLastFlagFromReachedMaterial X hk K source coins fixed ordinal coin cursor latch ownsA ownsB writesA
      reached Aj stage.modeRead stage.poseA grantA Hlease
  have wallZero(l:Fin k):texEpochLaneGuideRead X.C.D X.C.hPositive (reached.tapeB H) l.castSucc=false:=by
    have hW:W0≤H:=Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
    have et:0≤Int.ofNat e:=Int.natCast_nonneg _
    have mt:0≤Int.ofNat (4*m):=Int.natCast_nonneg _
    have nonneg:0≤Int.ofNat (u-1):=Int.natCast_nonneg _
    have top:H≤Bc-2:=by
      change W0+Int.ofNat (6*m)<ALo at far
      change ALo+Int.ofNat (u-1)=Bc-2 at high
      omega
    exact stage.zeroCues l H hW (by omega)
  have facts:=texActualMovingEndingFlagLocalTransportMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB
    X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank (lift (texActualR6MovingLastEntryMaterial 0 W rfl)) false
    Aj Bp W0 Bc B0 ALo m u e j K returnPaid center reverse used logicalOut before resumed reached reached flag stage mp (by omega) high signRoom
    (fun _=>rfl) (fun _ _=>rfl) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) (fun _ _=>rfl) wallZero
    oldA offA (fun z=>congrArg (fun T=>stationarySlotOld gr (T z)) echo)
    (fun z l=>congrArg (fun T=>texEpochLaneGuideRead X.C.D X.C.hPositive (T z) l) echo)
    (fun z _=>congrFun echo z) (fun no=>by cases no) (fun _=>echo) rawHome
    (fun z lo hi _=>wholeLeft z lo hi) (fun _=>wholeLeft)
  obtain ⟨extA,tile,beforeW,left,sign,wall,right,home,ruler,index,zeroCue,window,rawB⟩:=facts
  exact ⟨modeF,headA,headB.trans stage.poseB,bit,extA,tile,beforeW,left,sign,wall,right,home,ruler,index,zeroCue,window,rawB,work,visits⟩

end TwoTapes.Physical.Preparation
