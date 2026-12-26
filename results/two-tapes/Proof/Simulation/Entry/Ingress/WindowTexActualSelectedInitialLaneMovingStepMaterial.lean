module
public import WindowTexActualSelectedAnyLaneMeasuredWithMovingChartsMaterial
public import WindowTexActualInitialLaneInvariantStepMaterial
public import WindowTexActualInitialLaneConcreteAddressBridgeMaterial
public import WindowTexActualInitialLaneNormalizeMovingStepChartsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One actual selected lane step in the fixed all-lane controller.
At the genuinely reached invariant, the real local comparator and
every measured paid phase give the selected literal bank's actual
first terminal and clock. The same endpoint (only retagged to the
next lane entry) satisfies the exact physical/logical invariant.
No future clock or independently elected return is an input. -/
theorem texActualSelectedInitialLaneMovingStepMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g)
    (A1 Bp Dp Bc B0 : Int) (K N m L s u : Nat) (q : Fin k→Nat)
    (kp : 0<k) (mp : 0<m) (up : 0<u) (uScale : u≤2*m) (header : s+1≤L) (Kroom : 8≤K)
    (scale : L=(N+2)*m) (parentPose : Dp=Bp+Int.ofNat s)
    (layout : Bc=Dp+Int.ofNat (4*L+1+(k+10+2)*m))
    (room : Dp+Int.ofNat (4*L)<Bc-2) (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (qCap : ∀ l,q l≤4*L) (qFit : ∀ l,texActualInitialLaneUsedMaterial L (q l)≤m)
    (beforeB : Int→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (stationEnd : ∀ i≤4*L,decide (stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB (Dp+Int.ofNat i))))))=(1:Fin 2))=decide (i=4*L))
    (ownsA ownsB writesA writesB : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i)∧writesA (A1+Int.ofNat i))
    (station : ∀ i≤4*L,ownsB (Dp+Int.ofNat i))
    (corridor : ∀ z,Dp≤z → z≤Bc-2 → ownsB z)
    (deposit : ∀ i<m,ownsB (B0+Int.ofNat i)∧writesB (B0+Int.ofNat i))
    (rect : ∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z)
    (parentB : ∀ z,Dp≤z → z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m) → ownsB z∧writesB z)
    (lane : Fin k)
    (x : Configuration (texActualR6OneLaneCountMaterial k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (inv : TexActualInitialLaneInvariantMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler A1 Dp Bc B0 K N m L q beforeB lane.val x)
    (beforeA : Int→Fin (TexActualSuccessShiftA p a))
    (moving : TexActualInitialLaneMovingChartsMaterial hN hw ha hA hp G hg A1 Dp Bc K N m L lane.val beforeA beforeB x) :
    let order:=texActualSelectedAllLaneOrderMaterial G hg hp ha hA hd hh hr E lane
    let comps:=fun neg=>texActualSelectedAllLaneComponentsMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler neg
    let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexFixedArithFullB p b) hg
    let bank:=texActualSelectedDistinctHighSignedLaneTableMaterial order (comps false) (comps true) back
    ∃ paid,0<paid ∧ paid≤(7*K+2*(k+10)+2*k+114)*L ∧
      let R:=run bank x
      ((R paid).state=texActualR6LaneForwardStopMaterial k∨(R paid).state=texActualR6LaneNegativeStopMaterial k) ∧
      (∀ t<paid,(R t).state≠texActualR6LaneForwardStopMaterial k ∧ (R t).state≠texActualR6LaneNegativeStopMaterial k) ∧
      (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧
      TexActualInitialLaneInvariantMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler A1 Dp Bc B0 K N m L q beforeB
        (lane.val+1) (phaseSpliceView (texActualR6LaneEntryMaterial k) (R paid)) ∧
      TexActualInitialLaneMovingChartsMaterial hN hw ha hA hp G hg A1 Dp Bc K N m L (lane.val+1) beforeA beforeB
        (phaseSpliceView (texActualR6LaneEntryMaterial k) (R paid)) := by
  intro order comps back bank
  let c:=phaseSpliceView (0:Fin 13) x
  let q0:=q lane
  let p0:=2*L
  let used:=texActualInitialLaneUsedMaterial L q0
  let negative:=texActualInitialLaneReverseMaterial L q0
  have cA : c.headA=A1 := inv.headA
  have cB : c.headB=Dp := inv.headB
  have oldMirror (z : Int) (lo : Dp≤z) (hi : z≤Bc-2) : texEpochMirrorHighMarker G hg (c.tapeB z)=decide (z=Bc-2) := by
    rw [show c.tapeB=x.tapeB from rfl,inv.mirror z lo hi,ite_eq_right (Nat.ne_of_lt lane.isLt)]
  have actualEnd (i : Nat) (h : i≤4*L) : decide (stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Dp+Int.ofNat i))))))=(1:Fin 2))=decide (i=4*L) := by
    rw [show c.tapeB=x.tapeB from rfl,inv.stationRaw i h]
    exact stationEnd i h
  have actualMark (i : Nat) (h : i≤max p0 q0) :
      texEpochLaneGuideRead G hg (c.tapeB (Dp+Int.ofNat i)) lane.castSucc=decide (i=p0) ∧
      texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane (c.tapeB (Dp+Int.ofNat i))=decide (i=q0) := inv.future lane le_rfl i h
  obtain ⟨j,jCap,j2,j2Cap,hit,first,visits,clock,hAout,hBout,endA,endB,otherA,otherB,
    aShort,aCap,aOrigin,aFirst,aWhole,aSentinel,bRaw,bLeft,bHigh,bFuture,bWLeft,bWHigh,bSign,bShort,bMirror,
    currentIncoming,currentWindow,currentFlag,navWhole,laterShort,inclusive,exteriorTyped⟩:=
    texActualSelectedAnyLaneMeasuredWithMovingChartsMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler c rfl
      A1 Dp Bc B0 cA cB K N m L q0 mp Kroom scale (qCap lane) layout room shortHigh inv.short inv.firstHigh inv.origin
      inv.whole inv.sentinel oldMirror inv.bShort ownsA ownsB writesA writesB parentA station corridor deposit Bp s u kp up uScale
      header parentPose inv.stationLeft actualEnd inv.wLeft inv.wHigh rect parentB moving.2.2.1 (qFit lane) actualMark
  let orderPaid:=max p0 q0+1+(if p0<q0 then q0-p0+1 else 0)+m
  let orderOut:=run order c orderPaid
  let reachPaid:=m+(Bc-2-orderOut.headB).toNat+1
  let reflectPaid:=20*m+K*m+3
  let broadcastPaid:=N*(K*m+m+3)+1+((N+1)*(K*m)+1+K*m+1)
  let cleanPaid:=1+(K*m+1)
  let signPaid:=(k+10+12)*m+lane.val+2
  let highPaid:=(8*m+1+lane.val)+4*L+3
  let advancePaid:=K*m+1
  let incomingPaid:=q0+1+(if N=0∨used=0 then 1 else 6*m+2)+(N*(K*m+3)+1)
  let clearPaid:=(4*L-j+1)+(4*L+1)+((N+1)*(K*m)+1)
  let stagePaid:=(q0+1)+6*m+1+(4*(6*m+1)+(4*L-j2+2))
  let backPaid:=6*m+4*L+3
  let suffixPaid:=((reachPaid+(reflectPaid+broadcastPaid))+(cleanPaid+((signPaid+highPaid)+advancePaid)))+
      (incomingPaid+((clearPaid+stagePaid)+backPaid))
  let paid:=orderPaid+suffixPaid
  let nMode:=texActualR6LaneSuffixCountMaterial k
  let seed:=phaseSpliceOldCfg nMode (phaseSpliceOldCfg nMode c)
  have seedEq : seed=x := by
    cases x with
    | mk st tapeA tapeB headA headB =>
      have stateEq : st=texActualR6LaneEntryMaterial k := inv.entry
      subst st
      rfl
  let endCfg:=run bank seed paid
  let y:=phaseSpliceView (texActualR6LaneEntryMaterial k) endCfg
  have p0Pos : 0<max p0 q0+1 := Nat.succ_pos _
  have orderPos : 0<orderPaid := p0Pos.trans_le
    ((Nat.le_add_right (max p0 q0+1) (if p0<q0 then q0-p0+1 else 0)).trans
      (Nat.le_add_right _ m))
  have paidPos : 0<paid := orderPos.trans_le (Nat.le_add_right orderPaid suffixPaid)
  have paidCap : paid≤(7*K+2*(k+10)+2*k+114)*L := clock
  have hitTyped : endCfg.state=texActualR6LaneForwardStopMaterial k∨endCfg.state=texActualR6LaneNegativeStopMaterial k := hit
  have firstTyped : ∀ t<paid,(run bank seed t).state≠texActualR6LaneForwardStopMaterial k ∧
      (run bank seed t).state≠texActualR6LaneNegativeStopMaterial k := first
  have visitsTyped : ∀ t≤paid,ownsA (run bank seed t).headA∧ownsB (run bank seed t).headB := visits
  obtain ⟨_,_,_,wPose,hPose,_,_,_,_⟩:=texActualInitialLaneConcreteAddressBridgeMaterial Bp Dp Bc B0 k K s u m L lane.val N q0 kp
    lane.isLt mp up uScale Kroom scale header parentPose layout shortHigh (qFit lane)
  obtain ⟨nextInv,nextMoving⟩:=texActualInitialLaneNormalizeMovingStepChartsMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler
    A1 Bp Dp Bc B0 (Bp+Int.ofNat s+Int.ofNat (4*L+1)) (Bp+Int.ofNat s+Int.ofNat (4*L+1)+Int.ofNat ((k+10+2)*m)-2)
    K N m L s u q lane kp up uScale Kroom header parentPose layout shortHigh wPose hPose.symm mp scale qCap (qFit lane)
    beforeB x y inv rfl hAout hBout aShort aCap aOrigin aFirst aWhole aSentinel bRaw bLeft bHigh bFuture bWLeft bWHigh
    bShort bMirror otherA otherB bSign currentIncoming currentWindow currentFlag beforeA moving navWhole laterShort inclusive exteriorTyped
  have reached : y=phaseSpliceView (texActualR6LaneEntryMaterial k) (run bank x paid) := by
    change phaseSpliceView (texActualR6LaneEntryMaterial k) (run bank seed paid)=_
    rw [seedEq]
  refine ⟨paid,paidPos,paidCap,?_,?_,?_,?_⟩
  · rw [←seedEq]
    exact hitTyped
  · rw [←seedEq]
    exact firstTyped
  · rw [←seedEq]
    exact visitsTyped
  · rw [←reached]
    exact ⟨nextInv,nextMoving⟩

end TwoTapes.Physical.Preparation
