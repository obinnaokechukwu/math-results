module
public import WindowTexActualInitialLaneFrontProducerMaterial
public import WindowTexActualInitialLaneMiddleProducerMaterial
public import WindowTexActualInitialLaneBroadcastAChartCustodyMaterial
public import WindowTexActualInitialLaneConcreteAddressBridgeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact reached front and middle typed receipts, using the actual measured local phase producers. No tail, no final conjunction and no computation of a future run. -/
theorem texActualInitialLaneConcreteFrontMiddleMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (filler : Fin g)
    (c : Configuration 13 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (entry : c.state=0) (A1 Dp Bc B0 : Int) (atA1 : c.headA=A1) (atDp : c.headB=Dp)
    (K N m L q0 : Nat) (mp : 0<m) (Kroom : 8≤K) (scale : L=(N+2)*m)
    (qCap : q0≤4*L) (layout : Bc=Dp+Int.ofNat (4*L+1+((k+10)+2)*m))
    (room : Dp+Int.ofNat (4*L)<Bc-2) (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (firstShort : ∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (c.tapeA (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m))
    (firstHigh : ∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA (A1+Int.ofNat i))))=decide (i+1=K*m))
    (origin : ∀ i≤(N+1)*(K*m),texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (c.tapeA (A1+Int.ofNat i))=decide (i=0))
    (whole : ∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (c.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m))
    (sentinel : ∀ j≤N,stationarySlotPayload (by decide : 0<2)
      (c.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0))
    (unique : ∀ z,Dp≤z→z≤Bc-2 → texEpochMirrorHighMarker G hg (c.tapeB z)=decide (z=Bc-2))
    (bShort : ∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (c.tapeB (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m))
    (ownsA ownsB writesA writesB : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i)∧writesA (A1+Int.ofNat i))
    (station : ∀ i≤4*L,ownsB (Dp+Int.ofNat i))
    (corridor : ∀ z,Dp≤z→z≤Bc-2→ ownsB z)
    (deposit : ∀ i<m,ownsB (B0+Int.ofNat i)∧writesB (B0+Int.ofNat i))
    (Bp : Int) (s u : Nat) (kp : 0<k) (up : 0<u) (uScale : u≤2*m) (header : s+1≤L)
    (parentPose : Dp=Bp+Int.ofNat s)
    (stationLeft : ∀ i≤4*L,texEpochRecordLeftRead hg (c.tapeB (Dp+Int.ofNat i))=decide (i=0))
    (stationEnd : ∀ i≤4*L,decide (stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Dp+Int.ofNat i))))))=(1:Fin 2))=decide (i=4*L))
    (wLeft : ∀ z,Dp+Int.ofNat (4*L+1)≤z → z<Bc-2 → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=Dp+Int.ofNat (4*L+1)))
    (wHigh : ∀ i≤6*m,texEpochLaneGuideRead G hg (c.tapeB (Dp+Int.ofNat (4*L+1)+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (rect : ∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z)
    (parentB : ∀ z,Dp≤z → z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m) → ownsB z∧writesB z) :
    let p0:=2*L
    let used:=if q0<p0 then p0-q0 else q0-p0
    let gr:=texEpochRecordGuidePos hg
    let data:=texActualFirstReturnBDataMaterial hp hd hh hr gr
    let returned:=fun w=>(E (data w) lane).2
    let enter:=fun w=>texEpochLaneGuideRead G hg w lane.castSucc
    used≤m →
    (∀ i≤max p0 q0,enter (c.tapeB (Dp+Int.ofNat i))=decide (i=p0) ∧
      returned (c.tapeB (Dp+Int.ofNat i))=decide (i=q0)) →
    let order:=texActualSelectedAllLaneOrderMaterial G hg hp ha hA hd hh hr E lane
    let orderPaid:=max p0 q0+1+(if p0<q0 then q0-p0+1 else 0)+m
    let orderOut:=run order c orderPaid
    let low:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
    let reach:=texActualFirstOrderReachMirrorTableMaterial (b:=TexFixedArithFullB p b) G hg low
    let reachSeed:=phaseSpliceView (0:Fin 4) orderOut
    let reachPaid:=m+(Bc-2-orderOut.headB).toNat+1
    let mirrorOut:=run reach reachSeed reachPaid
    let reflect:=texActualSelectedFirstReflect36TableMaterial h0 hN hw ha hA hg hb hp hB hd hh hr E lane filler
    let reflectSeed:=phaseSpliceView (0:Fin 36) mirrorOut
    let reflectPaid:=20*m+K*m+3
    let reflectOut:=run reflect reflectSeed reflectPaid
    let prefB:=texActualSelectedBroadcastMirrorPrefixMaterial hg hp hd hh hr E lane
    let highB:=fun w=>rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
    let lowB:=fun w=>rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
    let broadcast:=texActualSelectedBroadcast10TableMaterial h0 hN hw ha hA hp E lane prefB highB lowB
    let broadcastSeed:=phaseSpliceView (0:Fin 10) reflectOut
    let broadcastPaid:=N*(K*m+m+3)+1+((N+1)*(K*m)+1+K*m+1)
    let broadcastOut:=run broadcast broadcastSeed broadcastPaid
    let n:=k+10
    let W:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let high:=W+Int.ofNat ((n+2)*m)-2
    let negative:=decide (q0<p0)
    let recordEnd:=fun w : Fin (TexFixedArithFullB p b)=>decide
      (stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w)))=(1:Fin 2))
    let lastLane:=decide (lane.val+1=k)
    let cleanTable:=texActualSelectedFirstCleanupRewindTableMaterial (b:=TexFixedArithFullB p b) h0 hN hw ha hA hp G hg lastLane
    let cleanPaid:=1+(K*m+1)
    let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
    let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
    let signTable:=texActualFirstSignUniformTableMaterial (b:=TexFixedArithFullB p b) G hg negative lo hi lane
    let signPaid:=(n+12)*m+lane.val+2
    let sign:=W+Int.ofNat (8*m+1+lane.val)
    let DpLocal:=Bp+Int.ofNat s
    let highTable:=texActualMirrorToStationaryHighAuthorTableMaterial (a:=TexActualSuccessShiftA p a) G hg recordEnd
    let highPaid:=(8*m+1+lane.val)+4*L+3
    let navHigh:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let advance:=texActualAdvanceFirstSlotTableMaterial (b:=TexEpochRecordGuideSize r*TexFixedArithFullB p b) navHigh
    let advancePaid:=K*m+1
    let F : TexActualInitialLaneFrontTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b):=
      ⟨order,c,orderPaid,reach,reachPaid,reflect,reflectPaid,broadcast,broadcastPaid⟩
    let MF : TexActualInitialLaneMiddleTraceMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b):=
      ⟨broadcastOut,cleanTable,cleanPaid,signTable,signPaid,highTable,highPaid,advance,advancePaid⟩
    TexActualInitialLaneFrontReceiptMaterial h0 hN hw ha hA hp hb hB hd hh hr hg E lane F
      A1 Dp Bc B0 K N m L q0 used ownsA ownsB ∧
    TexActualInitialLaneMiddleReceiptMaterial G hg negative lastLane MF c.tapeB A1 DpLocal high sign K m L ownsA ownsB := by
  intro p0 used gr data returned enter usedFit charts order orderPaid orderOut low reach reachSeed reachPaid mirrorOut reflect
    reflectSeed reflectPaid reflectOut prefB highB lowB broadcast broadcastSeed broadcastPaid broadcastOut n W high negative recordEnd
    lastLane cleanTable cleanPaid lo hi signTable signPaid sign DpLocal highTable highPaid navHigh advance advancePaid F
    MF
  obtain ⟨two,widthBelow,wide,wPose,hPose,stationGap,wGap,qLower,qUpper⟩:=
    texActualInitialLaneConcreteAddressBridgeMaterial Bp Dp Bc B0 k K s u m L lane.val N q0 kp lane.isLt mp up uScale
      Kroom scale header parentPose layout shortHigh usedFit
  have wPoseTyped : W=Dp+Int.ofNat (4*L+1) := wPose
  have front : TexActualInitialLaneFrontReceiptMaterial h0 hN hw ha hA hp hb hB hd hh hr hg E lane F
      A1 Dp Bc B0 K N m L q0 used ownsA ownsB :=
    texActualInitialLaneFrontProducerMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler c entry
      A1 Dp Bc B0 atA1 atDp K N m L q0 mp Kroom scale qCap layout room shortHigh firstShort firstHigh origin
      whole sentinel unique bShort ownsA ownsB writesA writesB parentA station corridor deposit usedFit charts
  have early:=front.early
  have hit:=front.hit
  have orderClock:=front.orderClock
  have orderVisits:=front.orderVisits
  have reachCut:=front.reachCut
  have reachClock:=front.reachClock
  have reflectCut:=front.reflectCut
  have reflectClock:=front.reflectClock
  have broadcastCut:=front.broadcastCut
  have broadcastClock:=front.broadcastClock
  have bA:=front.bA
  have bB:=front.bB
  have bEcho:=front.bEcho
  have bInk:=front.bInk
  have bFlags:=front.bFlags
  have bNav:=front.bNav
  have bExterior:=front.bExterior
  have bOther:=front.bOther
  have oProtected:=front.oProtected
  have oOther:=front.oOther
  have rCap:=front.rCap
  have rRaw:=front.rRaw
  have rExterior:=front.rExterior
  have rGuide:=front.rGuide
  have rOther:=front.rOther
  have rBExterior:=front.rBExterior
  have rBShort:=front.rBShort
  have rOrigin:=front.rOrigin
  have rFirst:=front.rFirst
  have rWhole:=front.rWhole
  have bShortNow:=front.bShortNow
  have bCapNow:=front.bCapNow
  have bOrigin:=front.bOrigin
  have bFirst:=front.bFirst
  have bWholeChart:=front.bWhole
  have bATyped : broadcastOut.headA=A1+Int.ofNat (K*m) := front.bA
  have bHigh : broadcastOut.headB=high := front.bB.trans hPose
  have stationReflect (i : Nat) (h : i≤4*L) :
      reflectOut.tapeB (Dp+Int.ofNat i)=c.tapeB (Dp+Int.ofNat i) := by
    apply front.rBExterior
    intro j hj
    have below : Dp+Int.ofNat i<B0 := (Int.add_le_add_left (Int.ofNat_le.mpr h) Dp).trans_lt stationGap
    exact ne_of_lt (below.trans_le (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le j))))

  have rOriginFirst (i : Nat) (h : i≤K*m) := rOrigin i (h.trans wide)
  have rD (i : Nat) (h : i≤4*L) : reflectOut.tapeB (Bp+Int.ofNat s+Int.ofNat i)=c.tapeB (Bp+Int.ofNat s+Int.ofNat i) := by
    rw [←parentPose]; exact stationReflect i h
  have beforeMark (i : Nat) (h : i≤q0) : texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane
      (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))=decide (i=q0) := by
    rw [←parentPose]
    exact (charts i (h.trans (Nat.le_max_right _ _))).2
  have rawStationLeft (i : Nat) (h : i≤4*L) : texEpochRecordLeftRead hg (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))=decide (i=0) := by
    rw [←parentPose]; exact stationLeft i h
  have rawStationEnd (i : Nat) (h : i≤4*L) : recordEnd (stationarySlotOld (texEpochRecordGuidePos hg)
      (c.tapeB (Bp+Int.ofNat s+Int.ofNat i)))=decide (i=4*L) := by
    rw [←parentPose]; exact stationEnd i h
  have rawWLeft (z : Int) (lo : W≤z) (hi : z<high) : texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W) := by
    rw [wPoseTyped] at lo ⊢
    exact wLeft z lo (hi.trans_le hPose.symm.le)
  have rawWHigh (i : Nat) (h : i≤6*m) : texEpochLaneGuideRead G hg (c.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m) := by
    rw [wPoseTyped]; exact wHigh i h
  have bSentinel (j : Nat) (h : j≤N) : stationarySlotPayload (by decide : 0<2)
      (broadcastOut.tapeA (broadcastOut.headA+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0) := bFlags j h
  have bInkNow (j : Nat) (hj : j<N) (i : Nat) (hi : i<m) : let w:=broadcastOut.tapeA (broadcastOut.headA+Int.ofNat (j*(K*m)+i))
      texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w lane=
        ((texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E (reflectOut.tapeA (broadcastOut.headA+Int.ofNat (j*(K*m)+i))) lane).1,decide (i<used)) ∧
      texActualDetectorFixedShortRead hp ha hA w=rulerTwoBits (decide (i=0)) (decide (i+1=m)) ∧
      stationarySlotPayload (by decide : 0<2) w=0 := bInk j hj i hi
  have bWhole (j : Nat) (hj : j<N) (i : Nat) (hi : i<K*m) : rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (reflectOut.tapeA (broadcastOut.headA+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m) := by rw [bATyped]; exact rWhole j hj i hi
  have parentB' (z : Int) (lo : Bp+Int.ofNat s≤z) (hi : z≤Bp+Int.ofNat s+Int.ofNat (4*L+1)+Int.ofNat (6*m)) : ownsB z∧writesB z := by
    rw [←parentPose] at lo hi
    exact parentB z lo hi
  have middle : TexActualInitialLaneMiddleReceiptMaterial G hg negative lastLane MF c.tapeB A1 DpLocal high sign K m L ownsA ownsB :=
    texActualInitialLaneMiddleProducerMaterial h0 hN hw ha hA hp G hg lane negative broadcastOut
      A1 Bp K s u m L N kp mp up uScale two header Kroom c.tapeA orderOut.tapeA orderOut.tapeA reflectOut.tapeA
      c.tapeB reflectOut.tapeB bA firstShort oProtected rfl rRaw rOriginFirst bNav bExterior rGuide bEcho
      recordEnd rFirst rD rawStationLeft rawStationEnd ownsA ownsB writesB
      (fun i h=>(parentA i (h.trans_lt widthBelow)).1) (fun i h=>(parentA i h).1) bHigh rawWLeft rawWHigh rect
  exact ⟨front,middle⟩

end TwoTapes.Physical.Preparation
