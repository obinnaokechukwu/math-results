module
public import WindowTexActualInitialLaneConcreteAllReceiptsMaterial
public import WindowTexActualInitialLaneNamedMeasuredCutMaterial
public import WindowTexActualInitialLaneConcreteChartScalarsMaterial
public import WindowTexActualSelectedAllLanePhysicalTableMaterial
public import WindowTexActualSelectedAnyLaneReflectRawControlFromEntryMaterial
public import WindowTexActualInitialLaneNamedStageOffTrailAndRawControlMaterial
public import WindowTexActualInitialLaneNamedRawControlMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual completed selected physical logical lane on its original literal two-branch bank. A single measured local receipt supplies every paid cut, exact cast sign, chosen comparator branch, full clock, first-terminal exclusion and same reached physical tapes. Earlier logical lane data survives actual selected writes. -/
theorem texActualSelectedAnyLaneMeasuredRawControlMaterial {p a b k g r : Nat}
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
    (parentB : ∀ z,Dp≤z → z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m) → ownsB z∧writesB z)
 :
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
    let comps:=fun neg=>texActualSelectedAllLaneComponentsMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler neg
    let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexFixedArithFullB p b) hg
    let laneTable:=texActualSelectedDistinctHighSignedLaneTableMaterial order (comps false) (comps true) back
    let R:=run laneTable (phaseSpliceOldCfg (texActualR6LaneSuffixCountMaterial k)
      (phaseSpliceOldCfg (texActualR6LaneSuffixCountMaterial k) c))
    ∃ actualPaid,
      ((R actualPaid).state=texActualR6LaneForwardStopMaterial k∨(R actualPaid).state=texActualR6LaneNegativeStopMaterial k) ∧
      (∀ t<actualPaid,(R t).state≠texActualR6LaneForwardStopMaterial k ∧ (R t).state≠texActualR6LaneNegativeStopMaterial k) ∧
      (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr ((R actualPaid).tapeB z))=
        texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (c.tapeB z))) := by
  intro p0 used gr data returned enter usedFit charts order comps back laneTable R
  obtain ⟨j,j2,front,middle,tail⟩:=texActualInitialLaneConcreteAllReceiptsMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler c entry
    A1 Dp Bc B0 atA1 atDp K N m L q0 mp Kroom scale qCap layout room shortHigh firstShort firstHigh origin
    whole sentinel unique bShort ownsA ownsB writesA writesB parentA station corridor deposit Bp s u kp up uScale
    header parentPose stationLeft stationEnd wLeft wHigh rect parentB usedFit charts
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
  let cleanSeed:=phaseSpliceView (0:Fin 4) broadcastOut
  let cleanPaid:=1+(K*m+1)
  let cleaned:=run cleanTable cleanSeed cleanPaid
  let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let signTable:=texActualFirstSignUniformTableMaterial (b:=TexFixedArithFullB p b) G hg negative lo hi lane
  let signSeed:=phaseSpliceView (⟨0,by omega⟩ : Fin (19+k)) cleaned
  let signPaid:=(n+12)*m+lane.val+2
  let signOut:=run signTable signSeed signPaid
  let sign:=W+Int.ofNat (8*m+1+lane.val)
  let highTable:=texActualMirrorToStationaryHighAuthorTableMaterial (a:=TexActualSuccessShiftA p a) G hg recordEnd
  let highSeed:=phaseSpliceView (0:Fin 8) signOut
  let highPaid:=(8*m+1+lane.val)+4*L+3
  let highOut:=run highTable highSeed highPaid
  let navHigh:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let advance:=texActualAdvanceFirstSlotTableMaterial (b:=TexEpochRecordGuideSize r*TexFixedArithFullB p b) navHigh
  let advanceSeed:=phaseSpliceView (0:Fin 4) highOut
  let advancePaid:=K*m+1
  let highFinal:=run advance advanceSeed advancePaid
  let inlet:=phaseSpliceView (0:Fin 2) highFinal
  let width:=K*m
  let T:=texActualSelectedIncoming24TableMaterial hN hw ha hA hp hd hh hr E lane hg filler negative
  let seed:=phaseSpliceOldCfg 5 (phaseSpliceOldCfg 17 inlet)
  let paid:=q0+1+(if N=0∨used=0 then 1 else 6*m+2)+(N*(width+3)+1)
  let y:=run T seed paid
  let clearTable:=texActualSelectedClearStationaryAndReturnA1TableMaterial (b:=TexFixedArithFullB p b) h0 hN hw ha hA hp G hg lane
  let clearSeed:=phaseSpliceView (0:Fin 6) y
  let clearPaid:=(4*L-j+1)+(4*L+1)+((N+1)*width+1)
  let z:=run clearTable clearSeed clearPaid
  let q2:=phaseSpliceView (0:Fin 2) z
  let initialStart:=if N=0∨used=0 then Dp+Int.ofNat q0
    else signedRulerAddress (Dp+Int.ofNat q0) (texWindowTemplateBMotion negative) (3*m+1)
  let initialTrailing:=signedRulerAddress (Dp+Int.ofNat q0) (texWindowTemplateBMotion (!negative)) (3*m)
  let stageTable:=texActualSelectedTrailingAndInitialWindowTableMaterial h0 hN hw ha hA hp hd hh hr E lane G hg negative
  let stageSeed:=phaseSpliceOldCfg 12 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 12 q2))
  let stagePaid:=(q0+1)+6*m+1+(4*(6*m+1)+(4*L-j2+2))
  let stageOut:=run stageTable stageSeed stagePaid
  let backSeed:=phaseSpliceView (0:Fin 8) stageOut
  let backPaid:=6*m+4*L+3
  let final:=run back backSeed backPaid
  let P : TexActualSelectedLaneSuffixClocksMaterial:=⟨reachPaid,reflectPaid,broadcastPaid,cleanPaid,signPaid,highPaid,
    advancePaid,paid,clearPaid,stagePaid,backPaid⟩
  let suffixPaid:=((P.reach+(P.reflect+P.broadcast))+(P.cleanup+((P.sign+P.high)+P.advance)))+
    (P.incoming+((P.clear+P.stage)+P.back))
  let wholePaid:=orderPaid+suffixPaid
  let F : TexActualInitialLaneFrontTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b):=
    ⟨order,c,orderPaid,reach,reachPaid,reflect,reflectPaid,broadcast,broadcastPaid⟩
  let M : TexActualInitialLaneMiddleTraceMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b):=
    ⟨broadcastOut,cleanTable,cleanPaid,signTable,signPaid,highTable,highPaid,advance,advancePaid⟩
  let Q : TexActualInitialLaneTailTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b):=
    ⟨inlet,T,paid,clearTable,clearPaid,stageTable,stagePaid,back,backPaid⟩
  let start:=if N=0∨used=0 then inlet.headB+Int.ofNat q0 else
    signedRulerAddress (inlet.headB+Int.ofNat q0) (texWindowTemplateBMotion negative) (3*m+1)
  let trailing:=signedRulerAddress (q2.headB+Int.ofNat q0) (texWindowTemplateBMotion (!negative)) (3*m)
  let Wtail:=q2.headB+Int.ofNat (4*L+1)
  have frontTyped : TexActualInitialLaneFrontReceiptMaterial h0 hN hw ha hA hp hb hB hd hh hr hg E lane F
    A1 Dp Bc B0 K N m L q0 used ownsA ownsB := front
  have middleRaw : TexActualInitialLaneMiddleReceiptMaterial G hg negative lastLane M c.tapeB A1 (Bp+Int.ofNat s)
      high sign K m L ownsA ownsB := middle
  have middleTyped : TexActualInitialLaneMiddleReceiptMaterial G hg negative lastLane M c.tapeB A1 Dp high sign K m L ownsA ownsB := by
    rw [parentPose]; exact middleRaw
  have tailRaw : TexActualInitialLaneTailReceiptMaterial hp hd hh hr G hg E lane filler negative Q
      A1 (Bp+Int.ofNat s) start trailing Wtail K N m L used j j2 ownsA ownsB := tail
  have tailAtDp : TexActualInitialLaneTailReceiptMaterial hp hd hh hr G hg E lane filler negative Q
      A1 Dp start trailing Wtail K N m L used j j2 ownsA ownsB := by rw [parentPose]; exact tailRaw
  obtain ⟨Lp,wPose,hPose,stationGap,wGap,signLo,signHi,qLower,qUpper,trailCap⟩:=
    texActualInitialLaneConcreteChartScalarsMaterial Bp Dp Bc B0 k K s u m L lane.val N q0 kp lane.isLt mp up
      uScale Kroom scale header parentPose layout shortHigh usedFit
  have wPoseTyped : W=Dp+Int.ofNat (4*L+1) := wPose
  have hPoseTyped : Bc-2=high := hPose
  have WtailEq : Wtail=W := by
    have q2B : q2.headB=Dp := tailAtDp.clearB
    exact (congrArg (fun z : Int=>z+Int.ofNat (4*L+1)) q2B).trans wPoseTyped.symm
  have tailTyped : TexActualInitialLaneTailReceiptMaterial hp hd hh hr G hg E lane filler negative Q
      A1 Dp start trailing W K N m L used j j2 ownsA ownsB := by rw [←WtailEq]; exact tailAtDp
  have inletB : inlet.headB=Dp := middleTyped.highB
  have q2B : q2.headB=Dp := tailTyped.clearB
  have startEq : start=initialStart := by dsimp [start,initialStart]; rw [inletB]
  have trailingEq : trailing=initialTrailing :=
    congrArg (fun t=>signedRulerAddress (t+Int.ofNat q0) (texWindowTemplateBMotion (!negative)) (3*m)) q2B
  have positive : 0<P.reach ∧ 0<P.reflect ∧ 0<P.broadcast ∧ 0<P.cleanup ∧ 0<P.sign ∧
      0<P.high ∧ 0<P.advance ∧ 0<P.incoming ∧ 0<P.clear ∧ 0<P.stage ∧ 0<P.back :=
    texActualInitialLaneConcreteClocksPositiveMaterial k K N m L q0 used lane.val (Bc-2-orderOut.headB).toNat j j2
  obtain ⟨hit,first,visits,clock,finalA,finalB,headA,headB⟩:=
    texActualInitialLaneNamedMeasuredCutMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler
      order comps back signTable c P orderPaid A1 Dp Bc B0 high sign start trailing W K N m L q0 used j j2 ownsA ownsB
      positive rfl frontTyped middleTyped tailTyped
  have beforeMark (i : Nat) (h : i≤q0) : texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane
      (c.tapeB (Dp+Int.ofNat i))=decide (i=q0) := (charts i (h.trans (Nat.le_max_right _ _))).2
  obtain ⟨_,stageRaw⟩:=texActualInitialLaneNamedStageOffTrailAndRawControlMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler negative lastLane
    F M Q rfl rfl A1 Dp Bc B0 high sign start trailing W K N m L q0 used j j2 ownsA ownsB frontTyped middleTyped tailTyped
    Kroom mp scale qLower qUpper usedFit beforeMark rfl rfl rfl writesA writesB parentA parentB
  have reflectRaw : ∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (F.reflected.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (c.tapeB z)) :=
    texActualSelectedAnyLaneReflectRawControlFromEntryMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler c entry
      A1 Dp Bc B0 atA1 atDp K N m L q0 (k+10) mp Kroom scale qCap layout room shortHigh firstShort firstHigh origin
      unique bShort ownsA ownsB writesA writesB parentA station corridor deposit usedFit charts
  have rawControl:=texActualInitialLaneNamedRawControlMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler negative lastLane
    F M Q rfl rfl A1 Dp Bc B0 high sign start trailing W K N m L q0 used j j2 ownsA ownsB frontTyped middleTyped tailTyped reflectRaw stageRaw
  have endB : (R wholePaid).tapeB=Q.returned.tapeB := finalB
  refine ⟨wholePaid,hit,first,?_⟩
  intro z
  rw [endB]
  exact rawControl z

end TwoTapes.Physical.Preparation
