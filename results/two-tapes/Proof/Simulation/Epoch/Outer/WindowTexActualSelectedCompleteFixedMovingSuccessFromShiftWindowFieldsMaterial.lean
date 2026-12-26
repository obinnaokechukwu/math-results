module
public import WindowTexActualSelectedCompleteFixedMovingSuccessMountMaterial
public import WindowTexActualMovingSuccessContinuationWindowFieldsMaterialFromLowChart
public import WindowTexActualConcreteMovingSuccessCounterFactorsMaterial
public import WindowTexActualEnlargedMovingReturnGrantsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual selected success49 from the measured successful-shift
inlet. The original attained low-chart reference is sufficient;
no second allocator or hypothetical next physical state. -/
theorem texActualSelectedCompleteFixedMovingSuccessFromShiftWindowFieldsMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s j:Nat) (positive:0<s) (Kroom:8≤K) (more:j+1<2^texShortScale s) (A1 Bp:Int)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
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
    let _S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let _P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let _zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let _wrap (z:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) z (0:Fin 1) ordinal coin cursor latch
    let _Work:=texUnitOriginalRunWork (originalPaperPreDriver _P) source coins
    let gr:=texEpochRecordGuidePos X.C.hPositive
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr)
    let guide:=fun w:Fin BSize=>decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w=1)
    let loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
    let hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld gr w)))
    let nav:=texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let lane:Fin k:=⟨0,hk⟩
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let W0:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m)
    let B0:=Bp+Int.ofNat s+Int.ofNat (4*L+1+((k+10+1)*m-1))
    let ALo:=Bc-2-Int.ofNat (u-1)
    let H:=W0+Int.ofNat (6*m)
    let saved:=W0+Int.ofNat (7*m+1)
    let Aj:=A1+Int.ofNat (j*(K*m))
    let _AjNext:=A1+Int.ofNat ((j+1)*(K*m))
    ∀ (reference reached:Configuration Q A BSize),
    reached.state=lift (texActualR6MovingSuccessEntryMaterial 0 W rfl) →
    reached.headA=Aj → reached.headB=H →
    (∀ l:Fin k,∀z,H≤z→ z≤Bc-2→ texEpochLaneGuideRead X.C.D X.C.hPositive (reached.tapeB z) l.castSucc=false) →
    (∀ i≤m+1,texEpochRecordLeftRead X.C.hPositive (reached.tapeB (H+Int.ofNat i))=decide (i=m+1)) →
    (∀ z,H≤z→ z≤Bc-1→ guide (reached.tapeB z)=decide (z=Bc-1)) →
    (∀ i<u,let w:=reached.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) →
    (∀ i<m,let w:=reached.tapeB (B0+Int.ofNat i);loB w=decide (i=0)∧hiB w=decide (i+1=m)) →
    texSlotCounterValue u (fun i=>F.digit (reached.tapeB (ALo+Int.ofNat i)))=j →
    (∀ i<2^u,∀ t<K*m,rulerLowBit (unitRulerBits (nav (reference.tapeA (A1+Int.ofNat (i*(K*m)+t)))))=decide (t=0)) →
    (∀ z,rulerLowBit (unitRulerBits (nav (reached.tapeA z)))=rulerLowBit (unitRulerBits (nav (reference.tapeA z)))) →
    (∀ z,A1≤z→ z<A1+Int.ofNat (K*L)→ ownsA z∧writesA z) →
    (∀ z,Bp≤z→ z<Bp+Int.ofNat ((k+10+15)*L)→ ownsB z∧writesB z) →
    let fPaid:=m+4
    let aPaid:=((Bc-1)-saved).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u+(1+K*m)
    let rPaid:=(u+(m+(m+m))+u)+u+(4*m+2+4*m+1)+(((Bc-2)-H).toNat+1+1)
    let paid:=1+fPaid+aPaid+rPaid
    let localBase:=phaseSpliceView (0:Fin 2) reached
    let localSeed:=phaseSpliceOldCfg 26 (phaseSpliceOldCfg 15 (phaseSpliceOldCfg 6 localBase))
    let localTable:=texActualMovingSuccessContinuationTableMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive F loB hiB guide X.C.D X.C.hPositive lane
    let localEnd:=run localTable localSeed paid
    (∀ v,v<ALo→ stationarySlotOld gr (localEnd.tapeB v)=stationarySlotOld gr (reached.tapeB v)) ∧
    (∀ v,v<ALo→∀ l,l≠lane.castSucc→ texEpochLaneGuideRead X.C.D X.C.hPositive (localEnd.tapeB v) l=texEpochLaneGuideRead X.C.D X.C.hPositive (reached.tapeB v) l) ∧
    (∀ v,v<ALo→ v≠saved→ texEpochRecordLeftRead X.C.hPositive (localEnd.tapeB v)=texEpochRecordLeftRead X.C.hPositive (reached.tapeB v)) ∧
    (∀ z,nav (localEnd.tapeA z)=nav (reached.tapeA z)) :=by
  intro a b A BSize W pos close Q S P lift zero wrap Work gr F guide loB hiB nav lane L m u W0 Bc B0 ALo H saved Aj AjNext reference reached mode atA atB
    zeroGuide savedLeft rightChart arithChart shortChart index paintedLow guideHeld aRect bRect fPaid aPaid rPaid paid localBase localSeed localTable localEnd
  have live:j<2^u:=Nat.lt_of_succ_lt more
  obtain ⟨mp,_ep,up,uCap,layout0,shortHigh,arithHigh,whole,shortLease,_cross,_header,_headerGrant,corridor0,_recordGrant,wallGrant,_arithLease,_caller⟩:=
    texActualEnlargedMovingReturnGrantsMaterial s k K j positive Kroom live A1 Bp ownsA ownsB writesA writesB aRect bRect
  have layout:Bc=W0+Int.ofNat ((k+10+2)*m):=layout0
  have corridor (z:Int)(lo:W0≤z)(hi:z≤Bc+Int.ofNat (texShortExponent s)+Int.ofNat (4*m)):ownsB z∧writesB z:=corridor0 z lo hi
  have rectAll (i:Nat)(hi:i<2^u)(t:Nat)(ht:t<K*m):ownsA (A1+Int.ofNat (i*(K*m)+t)):=by
    have h:=(texActualMovingWholeSlotRectGrantMaterial s K i hi A1 ownsA writesA aRect t ht).1
    have addr:Int.ofNat (i*(K*m)+t)=Int.ofNat (i*(K*m))+Int.ofNat t:=(Int.ofNat_add_ofNat _ _).symm
    rw [addr]
    simpa only [Int.add_assoc] using h
  have fourRoom:4*m<K*m:=Nat.mul_lt_mul_of_pos_right (by omega) mp
  have flag:writesA reached.headA:=by
    rw [atA]
    have nonempty:0<K*m:=Nat.mul_pos (by omega) mp
    have write:ownsA (Aj+Int.ofNat 0)∧writesA (Aj+Int.ofNat 0):=whole 0 nonempty
    simpa using write.2
  have nextLease (i:Nat)(hi:i≤4*m):ownsA (AjNext+Int.ofNat i)∧writesA (AjNext+Int.ofNat i):=
    texActualMovingWholeSlotRectGrantMaterial s K (j+1) more A1 ownsA writesA aRect i (hi.trans_lt fourRoom)
  have topBc:Bc-1≤Bc+Int.ofNat (texShortExponent s)+Int.ofNat (4*m):=by
    have a:0≤Int.ofNat (texShortExponent s):=Int.ofNat_le.mpr (Nat.zero_le _)
    have b:0≤Int.ofNat (4*m):=Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  have wH:W0≤H:=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
  have arithGrant (i:Nat)(hi:i<u):ownsB (ALo+Int.ofNat i)∧writesB (ALo+Int.ofNat i):=by
    have margin:W0+Int.ofNat (8*m)≤Bc-1:=by
      rw [layout]
      exact (texActualEnlargedMovingSaverIncomingGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect).2.2.2.2.2
    have ub2:Int.ofNat (u-1)+2≤Int.ofNat (8*m):=by
      have h:Int.ofNat (u-1+2)≤Int.ofNat (8*m):=Int.ofNat_le.mpr (by omega)
      rw [show Int.ofNat (u-1+2)=Int.ofNat (u-1)+2 from (Int.ofNat_add_ofNat _ _).symm] at h
      exact h
    have ib:Int.ofNat i≤Int.ofNat (u-1):=Int.ofNat_le.mpr (by omega)
    have nn:0≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
    have lower:W0≤ ALo+Int.ofNat i:=by dsimp only [ALo]; omega
    have top:ALo+Int.ofNat i≤Bc-1:=by dsimp only [ALo]; omega
    exact corridor _ lower (top.trans topBc)
  have savedGrant:writesB saved:=by
    have hi:W0+Int.ofNat (8*m)≤Bc-1:=by
      rw [layout]
      exact (texActualEnlargedMovingSaverIncomingGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect).2.2.2.2.2
    have nn:W0≤saved:=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    have le:saved≤W0+Int.ofNat (8*m):=Int.add_le_add_left (Int.ofNat_le.mpr (by omega)) _
    exact (corridor _ nn (le.trans (hi.trans topBc))).2
  let view:=fun w:Fin (TexEpochRecordGuideSize X.C.h*(8*(2*(X.C.p*(4*(4*(4*(4*(2*b)))))))))=>
    stationarySlotPayload (by decide:0<8) (stationarySlotOld gr w)
  let readGuide:=fun w=>decide (stationarySlotPayload (h:=4) (by decide:0<2) (view w)=1)
  let loRead:=fun w=>rulerLowBit (stationarySlotOld (h:=4) (by decide:0<2) (view w))
  let hiRead:=fun w=>rulerHighBit (stationarySlotOld (h:=4) (by decide:0<2) (view w))
  let outerRead:=fun w:Fin (TexEpochRecordGuideSize X.C.h*(8*(2*(X.C.p*(4*(4*(4*(4*(2*b)))))))))=>stationarySlotPayload gr w
  obtain ⟨_guideOld,loOld,hiOld,outerOld,guideRaw⟩:=texActualConcreteMovingSuccessCounterFactorsMaterial X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr X.C.hPositive
  let c:=phaseSpliceView (0:Fin 2) reached
  have savedLeft':∀ i≤m+1,texEpochRecordLeftRead X.C.hPositive (c.tapeB (c.headB+Int.ofNat i))=decide (i=m+1):=by
    change ∀ i≤m+1,texEpochRecordLeftRead X.C.hPositive (reached.tapeB (reached.headB+Int.ofNat i))=decide (i=m+1)
    rw [atB]
    exact savedLeft
  have activeCorridor (z:Int)(lo:H≤z)(hi:z≤Bc-1):ownsB z:=(corridor z (wH.trans lo) (hi.trans topBc)).1
  have fields:=texActualMovingSuccessContinuationWindowFieldsMaterialFromLowChart X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    F loB hiB guide X.C.D X.C.hPositive lane X.C.E loRead hiRead outerRead loOld hiOld outerOld guideRaw
    c rfl A1 W0 Bc ALo B0 m (k+10) u j K mp (by omega) up uCap Kroom more atA atB layout arithHigh shortHigh
    (zeroGuide lane) savedLeft' rightChart arithChart shortChart index A1 reference rfl paintedLow guideHeld
    ownsA ownsB writesA writesB writesB rectAll flag nextLease activeCorridor arithGrant shortLease (wallGrant _ le_rfl) savedGrant
  exact fields

end TwoTapes.Physical.Preparation
