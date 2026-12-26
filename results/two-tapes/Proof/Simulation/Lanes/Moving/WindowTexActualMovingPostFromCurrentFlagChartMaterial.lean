module
public import WindowTexActualFirstPostStationaryEndpointCustodyMaterial
public import WindowTexActualMovingPostWritebackFromWallMaterialFromLowChart
public import WindowTexActualMovingPostWallFromResetMaterial
public import WindowTexActualConcreteMovingPostCountdownMeasuredMaterial
public import WindowTexActualMovingPostDecisionFromWritebackMaterial
public import WindowTexActualMovingPostHomesAfterDecisionMaterial
public import WindowTexActualR6MovingPostFourNativeMaterial
public import WindowTexActualMovingWritebackWholeStationaryChartMaterial
public import WindowTexActualFailedPostPriorPhysicalRawChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual moving writeback changes logical lane tuples. Its proven raw
control equality preserves the independent nested old body and physical
RecordEnd; its guide payload equality preserves the independent RecordLeft.
Neither whole B equality nor the logical tuple is required. -/
theorem texActualMovingWritebackStationaryWordFromRawControlMaterial {a p b h:Nat}
    (hp:0<p)(b0:0<2*b)(hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b))(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<h)
    (x y:Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) :
    let gr:=texEpochRecordGuidePos hg
    stationarySlotPayload gr x=stationarySlotPayload gr y →
    texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr x)=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr y) →
    texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp b0 hc hb hB hd hh hr hg (some (.inr x))=
      texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp b0 hc hb hB hd hh hr hg (some (.inr y)) ∧
    texEpochRecordLeftRead hg x=texEpochRecordLeftRead hg y :=by
  intro gr guides raw
  let rawX:=stationarySlotOld gr x
  let rawY:=stationarySlotOld gr y
  let bodyX:=unitRulerOld hd (unitRulerOld hh (unitRulerOld hr rawX))
  let bodyY:=unitRulerOld hd (unitRulerOld hh (unitRulerOld hr rawY))
  have oldEq:stationaryTaggedSlotOld hp bodyX=stationaryTaggedSlotOld hp bodyY:=congrArg (fun v=>v.2.2.2.2) raw
  have endEq:stationaryTaggedSlotLast bodyX=stationaryTaggedSlotLast bodyY:=congrArg (fun v=>v.2.2.2.1) raw
  have bit0:unitRulerBits rawX=unitRulerBits rawY:=congrArg Prod.fst raw
  have bit1:unitRulerBits (unitRulerOld hr rawX)=unitRulerBits (unitRulerOld hr rawY):=congrArg (fun v=>v.2.1) raw
  have bit2:unitRulerBits (unitRulerOld hh (unitRulerOld hr rawX))=unitRulerBits (unitRulerOld hh (unitRulerOld hr rawY)):=congrArg (fun v=>v.2.2.1) raw
  have observed:(texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr x).2=
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr y).2:=by
    change (stationaryTaggedSlotOld hp bodyX,stationaryTaggedSlotLast bodyX,unitRulerBits rawX,unitRulerBits (unitRulerOld hr rawX),unitRulerBits (unitRulerOld hh (unitRulerOld hr rawX)))=
      (stationaryTaggedSlotOld hp bodyY,stationaryTaggedSlotLast bodyY,unitRulerBits rawY,unitRulerBits (unitRulerOld hr rawY),unitRulerBits (unitRulerOld hh (unitRulerOld hr rawY)))
    rw [oldEq,endEq,bit0,bit1,bit2]
  refine ⟨texActualSelectedEndpointFromSharedStationaryObserverMaterial (a:=a) hp b0 hc hb hB hd hh hr hg x y observed,?_⟩
  change decide (stationarySlotPayload (by decide:0<2) (stationarySlotPayload gr x)=1)=
    decide (stationarySlotPayload (by decide:0<2) (stationarySlotPayload gr y)=1)
  rw [guides]

/-- The measured whole moving writeback raw/guide receipt preserves every
parent stationary observer and its independently stored left endpoint.
This aligns the exact selected post-writeback physical configuration to
the preceding actual parent station chart. -/
theorem texActualMovingWritebackStationaryEndpointFromRawControlMaterial
    {a p b h Q:Nat}
    (hp:0<p)(b0:0<2*b)(hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b))(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<h)
    (parent before after:Configuration Q a (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (Dp:Int) (L:Nat) :
    let gr:=texEpochRecordGuidePos hg
    let observe:=texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp b0 hc hb hB hd hh hr hg
    (∀z,stationarySlotPayload gr (after.tapeB z)=stationarySlotPayload gr (before.tapeB z)) →
    (∀z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (after.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (before.tapeB z))) →
    (∀i≤4*L,observe (some (.inr (before.tapeB (Dp+Int.ofNat i))))=observe (some (.inr (parent.tapeB (Dp+Int.ofNat i))))) →
    (∀i≤4*L,texEpochRecordLeftRead hg (before.tapeB (Dp+Int.ofNat i))=decide (i=0)) →
    (∀i≤4*L,observe (some (.inr (after.tapeB (Dp+Int.ofNat i))))=observe (some (.inr (parent.tapeB (Dp+Int.ofNat i)))))∧
    (∀i≤4*L,texEpochRecordLeftRead hg (after.tapeB (Dp+Int.ofNat i))=decide (i=0)) :=by
  intro gr observe guides raw prior left
  have kept (i:Nat):=texActualMovingWritebackStationaryWordFromRawControlMaterial (a:=a) hp b0 hc hb hB hd hh hr hg
    (after.tapeB (Dp+Int.ofNat i)) (before.tapeB (Dp+Int.ofNat i)) (guides _) (raw _)
  exact ⟨fun i hi=>(kept i).1.trans (prior i hi),fun i hi=>(kept i).2.trans (left i hi)⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original parent station through the actual moving post phases:
arithmetic reset changes only its own disjoint counter, the wall author
changes the independent guide but retains raw body/RecordLeft, and actual
moving writeback changes logical tuples while holding the proven native
nested raw control and outer payload. The actual final stationary observer
and independent RecordLeft therefore persist on the same selected result. -/
theorem texActualMovingPostStationaryCustodyFromCounterWallWritebackMaterial {a p b h Q:Nat}
    (hp:0<p)(b0:0<2*b)(hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b))(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<h)
    (parent base mid wall after:Configuration Q a (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (Dp ALo:Int) (L u:Nat) (separate:Dp+Int.ofNat (4*L)<ALo) :
    let gr:=texEpochRecordGuidePos hg
    let observe:=texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp b0 hc hb hB hd hh hr hg
    (∀z,(∀i<u,z≠ALo+Int.ofNat i)→ mid.tapeB z=base.tapeB z) →
    (∀z,stationarySlotOld gr (wall.tapeB z)=stationarySlotOld gr (mid.tapeB z)) →
    (∀z,texEpochRecordLeftRead hg (wall.tapeB z)=texEpochRecordLeftRead hg (mid.tapeB z)) →
    (∀z,stationarySlotPayload gr (after.tapeB z)=stationarySlotPayload gr (wall.tapeB z)) →
    (∀z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (after.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (wall.tapeB z))) →
    (∀i≤4*L,observe (some (.inr (base.tapeB (Dp+Int.ofNat i))))=observe (some (.inr (parent.tapeB (Dp+Int.ofNat i))))) →
    (∀i≤4*L,texEpochRecordLeftRead hg (base.tapeB (Dp+Int.ofNat i))=decide (i=0)) →
    (∀i≤4*L,observe (some (.inr (after.tapeB (Dp+Int.ofNat i))))=observe (some (.inr (parent.tapeB (Dp+Int.ofNat i)))))∧
    (∀i≤4*L,texEpochRecordLeftRead hg (after.tapeB (Dp+Int.ofNat i))=decide (i=0)) :=by
  intro gr observe resetOutside wallRaw wallLeft writeGuides writeRaw prior leftPrior
  have midByte (i:Nat)(hi:i≤4*L):mid.tapeB (Dp+Int.ofNat i)=base.tapeB (Dp+Int.ofNat i) :=by
    apply resetOutside
    intro j _hj
    have lt: Dp+Int.ofNat i<ALo:=(Int.add_le_add_left (Int.ofNat_le.mpr hi) Dp).trans_lt separate
    exact ne_of_lt (lt.trans_le (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le j))))
  have wallStation (i:Nat)(hi:i≤4*L):observe (some (.inr (wall.tapeB (Dp+Int.ofNat i))))=observe (some (.inr (parent.tapeB (Dp+Int.ofNat i)))) :=by
    have held : observe (some (.inr (wall.tapeB (Dp+Int.ofNat i))))=observe (some (.inr (mid.tapeB (Dp+Int.ofNat i)))) :=by
      unfold observe texActualSelectedStationaryEndpointObserveMaterial
      dsimp only
      rw [wallRaw]
    exact held.trans ((congrArg (fun w=>observe (some (.inr w))) (midByte i hi)).trans (prior i hi))
  have wallLeftChart (i:Nat)(hi:i≤4*L):texEpochRecordLeftRead hg (wall.tapeB (Dp+Int.ofNat i))=decide (i=0):=
    (wallLeft _).trans ((congrArg (texEpochRecordLeftRead hg) (midByte i hi)).trans (leftPrior i hi))
  exact texActualMovingWritebackStationaryEndpointFromRawControlMaterial hp b0 hc hb hB hd hh hr hg
    parent wall after Dp L writeGuides writeRaw wallStation wallLeftChart

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual concrete ending from the achieved flag chart. Every subsequent configuration is a literal native local run of the same post factory; no reset, wall, writer or decision chart is supplied. -/
theorem texActualMovingPostFromCurrentFlagChartMaterial {p a b k g r : Nat} (hk:0<k)
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (reverse : Fin k → Bool)
    (base : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (A1 ALo D0 W Bp Bc : Int) (u:Nat) (trail:Fin k → Int) (L K m slots n N s j : Nat)
    (mp:0<m) (Kp:8≤K) (stopLive:1+n<slots)
    (layout:W=D0+Int.ofNat (4*L)+1)
    (signRead:∀lane:Fin k,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat (8*m+1+lane.val))) (Fin.last k)=reverse lane)
    (firstShort:∀i<m,let w:=base.tapeA (A1+Int.ofNat i); rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m))
    (used:Fin k → Nat) (usedCap:∀ l,used l≤m)
    (chart:TexActualMovingPostParentLowChartMaterial A1 slots K m
      (fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))) base)
    (flags:∀i≤n,texEpochSlotOneWindowCap (base.tapeA (A1+Int.ofNat ((1+i)*(K*m))))=decide (i=n))
    (short:∀i<n,∀t<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
      (base.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)))=decide (t+1=m))
    (valid:∀lane:Fin k,∀i<n,∀t<m,(texEpochIncomingSlotDatum hp E (base.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).2=decide (t<used lane))
    (cap:∀i≤6*m,texEpochSlotOneWindowCap (base.tapeA (A1+Int.ofNat i))=decide (i=6*m))
    (home:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) →
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (base.tapeA z)=decide (z=A1))
    (wLeft:∀lane:Fin k,∀z,W≤z → z≤W+Int.ofNat (8*m+1+lane.val) → texEpochRecordLeftRead hg (base.tapeB z)=decide (z=W))
    (sLeft:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochRecordLeftRead hg (base.tapeB z)=decide (z=D0))
    (wWall:∀z,W≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (station:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=D0+Int.ofNat (4*L)))
    (trailChart:∀lane:Fin k,∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (base.tapeB z) lane.castSucc=decide (z=trail lane))
    (inside:∀lane:Fin k,∀d≤texOriginalActualEmittedCount (fun _=>used lane) n+6*m,D0≤texWindowTemplateBAddress (reverse lane) (trail lane) d∧
      texWindowTemplateBAddress (reverse lane) (trail lane) d≤D0+Int.ofNat (4*L))
    (ownsA ownsB writesA writesB:Int → Prop)
    (leaseA:∀i<slots,∀t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (homeLease:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) → ownsA z)
    (stageGrant:∀i≤6*m,writesA (A1+Int.ofNat i))
    (leaseB:∀lane:Fin k,∀z,D0≤z → z≤W+Int.ofNat (8*m+1+lane.val) → ownsB z)
    (grant:∀lane:Fin k,∀d≤texOriginalActualEmittedCount (fun _=>used lane) n+6*m,writesB (texWindowTemplateBAddress (reverse lane) (trail lane) d))
    (near:W≤ALo) (arithAway:W+Int.ofNat (6*m)<ALo)
    (baseEntry:base.state=0) (atA:base.headA=A1+Int.ofNat (j*(K*m))) (span:base.headB≤Bc-1)
    (up:0<u) (uCap:u≤2*m) (np:10≤N) (jLive:j<slots) (high:ALo+Int.ofNat (u-1)=Bc-2)
    (layoutBc:Bc=W+Int.ofNat ((N+2)*m)) (layoutHome:W=Bp+Int.ofNat s+Int.ofNat (4*L)+1)
    (rightChart:∀ v,base.headB≤v → v≤Bc-1 → decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (base.tapeB v)=1)=decide (v=Bc-1))
    (rightWall:∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-1 → decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (base.tapeB v)=1)=decide (v=Bc-1))
    (homeChart:∀ v,Bp≤v → v≤Bc-2 → decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (base.tapeB v)=1)=decide (v=Bp))
    (ruler:let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
      ∀ i<u,let w:=base.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u))
    (index:let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
      texSlotCounterValue u (fun i=>F.digit (base.tapeB (ALo+Int.ofNat i)))=j)
    (leftReset:∀ v,W≤v → v≤ALo → texEpochRecordLeftRead hg (base.tapeB v)=decide (v=W))
    (zero:∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-2 → texEpochLaneGuideRead D hg (base.tapeB v) (Fin.castSucc (⟨0,hk⟩:Fin k))=false)
    (park:ownsA base.headA) (wallPark:ownsA A1)
    (corridor:∀ v,base.headB≤v → v≤Bc-1 → ownsB v)
    (arith:∀ i<u,ownsB (ALo+Int.ofNat i)∧writesB (ALo+Int.ofNat i))
    (wallLease:∀ v,D0≤v → (v≤ALo∨v≤W+Int.ofNat (6*m)) → ownsB v)
    (wallGrant:writesB (D0+Int.ofNat (4*L)))
    (rightLease:∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-1 → ownsB v)
    (rightGrant:writesB (W+Int.ofNat (6*m)))
    (homeBLease:∀ v,Bp≤v → v≤Bc-2 → ownsB v)
    (parent out:TexActualVirtualRecordMaterial k g)
    (origin:Fin k → Int)
    (trailCoordinate:∀ l,parent.head l+(trail l-D0)-Int.ofNat (2*L)=texActualSignedWindowColumnMaterial origin reverse m 0 l)
    (stationRoom:D0+Int.ofNat (4*L)<ALo)
    (headRange:∀ l,let center:=texActualMovingCenterAtMaterial origin reverse used n
      center l-Int.ofNat (2*m)≤out.head l∧out.head l≤center l+Int.ofNat (2*m))
    (retired:TexActualMovingRetiredPayloadMaterial (texEpochIncomingSlotDatum hp E) A1 K m n origin reverse used out base.tapeA)
    (outside:TexActualMovingStationaryOutsideCoveredMaterial
      (fun w l=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) l)
      D0 L m n parent origin reverse used out base.tapeB)
    (window:∀ l i,i≤6*m →
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB (W+Int.ofNat i))) l=
      (out.data l (texActualSignedWindowColumnMaterial (texActualMovingCenterAtMaterial origin reverse used n) reverse m i l),
        decide (texActualSignedWindowColumnMaterial (texActualMovingCenterAtMaterial origin reverse used n) reverse m i l=out.head l))) :
    let counts:=fun (l:Fin k) (_:Nat)=>used l
    let post:=texActualR6ConcreteMovingPostBanksMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E
    let d:=((Bc-1)-base.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)
    let rPaid:=d+u+u+(j*(2*u+1+K*m)+2*u)
    let reset:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base rPaid
    let wPaid:=(reset.headB-W).toNat+1+1+1+1+(6*m+1)
    let wall:=texActualConcreteMovingPostWallReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base rPaid W m
    let cost:=fun l:Fin k=>texOriginalActualMovingWritebackLanePaid l.val m K L n A1 D0 W (trail l) (reverse l) (counts l)
    let bPaid:=texActualLaneClockMaterial cost k
    let written:=texActualConcreteMovingPostWritebackReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base rPaid A1 D0 W trail L K m n reverse counts
    let dPaid:=1+(((Bc-1)-written.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u)+(((Bc-2)-written.headB).toNat+1+1)
    let decided:=texActualConcreteMovingPostDecisionReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base rPaid A1 D0 W Bc ALo trail L K m n u reverse counts
    let fPaid:=((Bc-1)-decided.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)
    let hPaid:=s+4*L+1+6*m+1
    TexActualR6PostFourMeasuredMaterial post base rPaid wPaid bPaid dPaid ∧
    ((decided.state=(15:Fin 20) ∧ j+1≠2^u ∧
      ReadOnlyBankRun post.failedReanchor (phaseSpliceOldCfg 4 (phaseSpliceView (0:Fin 2) decided)) fPaid
        (5:Fin 6) A1 ALo ownsA ownsB) ∨
     (decided.state=(19:Fin 20) ∧ j+1=2^u ∧
      ReadOnlyBankRun post.lastHome (phaseSpliceView (0:Fin 2) decided) hPaid
        (1:Fin 2) A1 Bp ownsA ownsB)) ∧
    (∀ i≤4*L,∀ l:Fin k,let z:=texActualFixedRecordCoordinate parent L i l
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (decided.tapeB (D0+Int.ofNat i))) l=
        (out.data l z,decide (z=out.head l))) ∧
    dPaid≤(2*N+3)*m ∧
    (∀t≤rPaid,ownsA (run post.countdown (texActualPostResetSeedMaterial base) t).headA∧ownsB (run post.countdown (texActualPostResetSeedMaterial base) t).headB) ∧
    (∀t≤wPaid,ownsA (run post.wall (texActualPostWallSeedMaterial reset) t).headA∧ownsB (run post.wall (texActualPostWallSeedMaterial reset) t).headB) ∧
    (∀t≤bPaid,ownsA (run post.writeback (texActualPostWritebackSeedMaterial k wall) t).headA∧ownsB (run post.writeback (texActualPostWritebackSeedMaterial k wall) t).headB) ∧
    (∀t≤dPaid,ownsA (run post.decision (texActualPostDecisionSeedMaterial (k:=k) written) t).headA∧ownsB (run post.decision (texActualPostDecisionSeedMaterial (k:=k) written) t).headB) ∧
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (decided.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (base.tapeA z)) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (decided.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB z))) ∧
    (∀ i≤4*L,texActualSelectedStationaryEndpointObserveMaterial (a:=TexActualSuccessShiftA p a) hp b0 hc hb hB hd hh hr hg (some (.inr (decided.tapeB (D0+Int.ofNat i))))=
      texActualSelectedStationaryEndpointObserveMaterial (a:=TexActualSuccessShiftA p a) hp b0 hc hb hB hd hh hr hg (some (.inr (base.tapeB (D0+Int.ofNat i))))) ∧
    (∀ i≤4*L,texEpochRecordLeftRead hg (decided.tapeB (D0+Int.ofNat i))=decide (i=0)) ∧
    (∀ z,texEpochIncomingSlotProtected hp (decided.tapeA z)=texEpochIncomingSlotProtected hp (base.tapeA z)) ∧
    wPaid=(ALo-W).toNat+1+1+1+1+(6*m+1) ∧
    fPaid=((Bc-1)-(W+Int.ofNat (6*m))).toNat+1+(1+((Bc-1)-1-ALo).toNat+1) := by
  intro counts post d rPaid reset wPaid wall cost bPaid written dPaid decided fPaid hPaid
  obtain ⟨resetRun,resetStop,resetA,resetB,resetTape,_,resetHeld,resetOutside,_⟩:=
    texActualConcreteMovingPostCountdownMeasuredMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base
      baseEntry A1 Bc ALo u j (K*m) up (Nat.mul_pos (by omega) mp) atA span high rightChart ruler index
      (fun i hi t ht=>chart i (hi.trans_lt jLive) t ht) ownsA ownsB writesB park corridor arith
      (fun i hi t ht=>leaseA i (hi.trans_lt jLive) t ht)
  have wallLocal:=texActualMovingPostWallFromResetMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base rPaid A1 ALo D0 W L m mp
    layout near resetA resetB resetHeld leftReset wWall station ownsA ownsB writesB wallPark wallLease wallGrant
  obtain ⟨wallRun,wallStop,_,_,wallTape,_,wallOff,_,wallLeft,wallRaw⟩:=wallLocal
  have wbLocal:=texActualMovingPostWritebackFromWallMaterialFromLowChart hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E reverse
    base rPaid A1 ALo D0 W u trail L K m slots n mp Kp stopLive layout signRead firstShort counts (fun l _ _=>usedCap l) chart flags short valid cap home
    wLeft sLeft wWall station trailChart inside ownsA ownsB writesA writesB leaseA homeLease stageGrant leaseB grant near arithAway
    resetA resetB resetTape resetHeld resetOutside leftReset wallPark wallLease wallGrant
  obtain ⟨wbFirst,wbStop,wbVisits,wbA,wbB,emitted,remaining,_,writePayload,writeMirror,writeProt,_,exterior⟩:=wbLocal
  have decisionLocal:=texActualMovingPostDecisionFromWritebackMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base rPaid A1 D0 W Bc ALo
    trail L K m n N u j reverse counts mp np up uCap layout layoutBc high resetHeld
    wallOff
    wallRaw
    wbA
    wbB
    writePayload writeMirror zero rightWall ruler index ownsA ownsB writesB wallPark rightLease (fun i hi=>(arith i hi).1) rightGrant
  obtain ⟨decisionFirst,decisionState,decisionA,decisionB,decisionTapeA,decisionTapeB,decisionVisits,_,decisionCap⟩:=decisionLocal
  have decidedB:decided.headB=W+Int.ofNat (6*m):=decisionB.trans wbB
  have homes:=texActualMovingPostHomesAfterDecisionMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base rPaid A1 D0 W Bc ALo Bp
    trail L K m n N u j s reverse counts mp np up uCap layoutBc high resetHeld
    wallRaw writeMirror decisionState decisionA decidedB
    decisionTapeB rightWall homeChart ruler layoutHome ownsA ownsB wallPark rightLease (fun i hi=>(arith i hi).1) homeBLease
  have stationChart:=texActualMovingWritebackWholeStationaryChartMaterial (texEpochIncomingSlotDatum hp E)
    (fun w l=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) l)
    A1 D0 W ALo L K m n parent out origin reverse used trail base.tapeA base.tapeB written.tapeB trailCoordinate stationRoom usedCap headRange retired outside window
    emitted remaining exterior
  have aEcho:decided.tapeA=written.tapeA:=decisionTapeA
  have bEcho:decided.tapeB=written.tapeB:=decisionTapeB
  have wallA:wall.tapeA=base.tapeA:=wallTape.trans resetTape
  have protectedHeld (z:Int):texEpochIncomingSlotProtected hp (decided.tapeA z)=texEpochIncomingSlotProtected hp (base.tapeA z):=
    (congrArg (texEpochIncomingSlotProtected hp) (congrFun aEcho z)).trans
      ((writeProt z).trans (congrArg (texEpochIncomingSlotProtected hp) (congrFun wallA z)))
  have nav z:texActualMovingStageNavReadMaterial hN hw ha hA hp (decided.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (base.tapeA z):=
    (texActualMovingStageObserversHeldMaterial hN hw ha hA hp (decided.tapeA z) (base.tapeA z) (protectedHeld z)).2.1
  have mirror z:texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (decided.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB z)):=by
    have normalized:=texActualConcreteCountdownNormalizedObserversMaterial hk hg b0 hc hb hp hB hd hh hr E
      (reset.tapeB z) (base.tapeB z) (resetHeld z)
    exact (congrArg (fun w=>texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) w)) (congrFun bEcho z)).trans
      ((writeMirror z).trans ((congrArg (texEpochMirrorRawControl hp hd hh hr) (wallRaw z)).trans normalized.2.2.2.2.2.2.2.2.1))
  have stationaryCustody:=texActualMovingPostStationaryCustodyFromCounterWallWritebackMaterial hp b0 hc hb hB hd hh hr hg
    base base (phaseSpliceView (0:Fin 2) reset) (phaseSpliceView (0:Fin 2) wall) (phaseSpliceView (0:Fin 2) written) D0 ALo L u stationRoom
    resetOutside
    wallRaw
    wallLeft
    writePayload
    writeMirror
    (fun _ _=>rfl)
    (by intro i hi; have nonneg:0≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
        exact (sLeft _ (by omega) (Int.add_le_add_left (Int.ofNat_le.mpr hi) _)).trans
          (decide_eq_decide.mpr ⟨fun equal=>Int.ofNat_inj.mp (Int.add_left_cancel (equal.trans (Int.add_zero D0).symm)),fun equal=>by rw [equal]; simp⟩))
  have four:TexActualR6PostFourMeasuredMaterial post base rPaid wPaid bPaid dPaid:=
    texActualR6PostFourMeasuredFromNativeMaterial post base rPaid wPaid bPaid dPaid ownsA ownsB resetRun resetStop wallRun wallStop wbFirst wbStop decisionFirst
  refine ⟨four,homes,?_,decisionCap,resetRun.visits,wallRun.visits,wbVisits,decisionVisits,nav,mirror,?_,?_,protectedHeld,?_,?_⟩
  · intro i hi l
    rw [bEcho]
    exact stationChart i hi l
  · intro i hi
    rw [bEcho]
    exact stationaryCustody.1 i hi
  · intro i hi
    rw [bEcho]
    exact stationaryCustody.2 i hi
  · change (reset.headB-W).toNat+1+1+1+1+(6*m+1)=_
    exact congrArg (fun z:Int=>(z-W).toNat+1+1+1+1+(6*m+1)) (show reset.headB=ALo from resetB)
  · change ((Bc-1)-decided.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)=_
    rw [decidedB]

end TwoTapes.Physical.Preparation
