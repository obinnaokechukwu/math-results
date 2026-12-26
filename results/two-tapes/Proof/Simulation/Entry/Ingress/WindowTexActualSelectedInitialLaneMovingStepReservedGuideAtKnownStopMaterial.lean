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
theorem texActualSelectedInitialLaneMovingStepReservedGuideAtKnownStopMaterial {p a b k g r : Nat}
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
    (moving : TexActualInitialLaneMovingChartsMaterial hN hw ha hA hp G hg A1 Dp Bc K N m L lane.val beforeA beforeB x) (knownPaid:Nat) :
    let order:=texActualSelectedAllLaneOrderMaterial G hg hp ha hA hd hh hr E lane
    let comps:=fun neg=>texActualSelectedAllLaneComponentsMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler neg
    let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexFixedArithFullB p b) hg
    let bank:=texActualSelectedDistinctHighSignedLaneTableMaterial order (comps false) (comps true) back
    let R:=run bank x
    ((R knownPaid).state=texActualR6LaneForwardStopMaterial k∨(R knownPaid).state=texActualR6LaneNegativeStopMaterial k) →
    (∀ t<knownPaid,(R t).state≠texActualR6LaneForwardStopMaterial k ∧ (R t).state≠texActualR6LaneNegativeStopMaterial k) →
    ∀ z,Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)≤z →
      z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m) →
      texEpochLaneGuideRead G hg ((R knownPaid).tapeB z) (Fin.last k)=
      texEpochLaneGuideRead G hg (x.tapeB z) (Fin.last k) := by
  intro order comps back bank R knownHit knownFirst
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
  obtain ⟨j,_jCap,j2,_j2Cap,hit,first,_visits,_clock,_hAout,_hBout,_endA,_endB,_otherA,_otherB,
    _aShort,_aCap,_aOrigin,_aFirst,_aWhole,_aSentinel,_bRaw,_bLeft,_bHigh,_bFuture,_bWLeft,_bWHigh,bSign,_bShort,_bMirror,
    _currentIncoming,_currentWindow,_currentFlag,_navWhole,_laterShort,_inclusive,_exteriorTyped⟩:=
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
  have hitTyped : (run bank seed paid).state=texActualR6LaneForwardStopMaterial k∨
      (run bank seed paid).state=texActualR6LaneNegativeStopMaterial k := hit
  have firstTyped : ∀ t<paid,(run bank seed t).state≠texActualR6LaneForwardStopMaterial k ∧
      (run bank seed t).state≠texActualR6LaneNegativeStopMaterial k := first
  rw [seedEq] at hitTyped firstTyped
  have clockEq : paid=knownPaid := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro earlier
      rcases knownHit with h|h
      · exact (firstTyped knownPaid earlier).1 h
      · exact (firstTyped knownPaid earlier).2 h
    · apply Nat.le_of_not_gt
      intro earlier
      rcases hitTyped with h|h
      · exact (knownFirst paid earlier).1 h
      · exact (knownFirst paid earlier).2 h
  obtain ⟨_,_,_,wPose,_,_,_,_,_⟩:=texActualInitialLaneConcreteAddressBridgeMaterial Bp Dp Bc B0 k K s u m L lane.val N q0 kp
    lane.isLt mp up uScale Kroom scale header parentPose layout shortHigh (qFit lane)
  intro z lo hi
  let W0:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
  let H:=W0+Int.ofNat ((k+10+2)*m)-2
  let sign:=W0+Int.ofNat (8*m+1+lane.val)
  have wEq : W0=Dp+Int.ofNat (4*L+1) := wPose
  have loW : W0≤z := by
    rw [wEq]
    exact (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le (6*m)))).trans lo
  have hiW : z≤W0+Int.ofNat (8*m) := by
    rw [wEq]
    exact hi
  have signNat : 8*m<8*m+1+lane.val := by omega
  have signBound : W0+Int.ofNat (8*m)<sign :=
    Int.add_lt_add_left (Int.ofNat_lt.mpr signNat) W0
  have signLt : z<sign := hiW.trans_lt signBound
  have mBound : 12*m≤(k+10+2)*m := Nat.mul_le_mul_right m (by omega)
  have gapNat : 8*m+2<(k+10+2)*m := (show 8*m+2<12*m by omega).trans_le mBound
  have gapCast : Int.ofNat (8*m+2)<Int.ofNat ((k+10+2)*m) := Int.ofNat_lt.mpr gapNat
  have gapInt : Int.ofNat (8*m)+2<Int.ofNat ((k+10+2)*m) := by
    have packed : Int.ofNat (8*m+2)=Int.ofNat (8*m)+Int.ofNat 2 := Int.natCast_add (8*m) 2
    rw [packed] at gapCast
    have two : Int.ofNat 2=(2:Int) := rfl
    rw [two] at gapCast
    exact gapCast
  have mirrorBound : W0+Int.ofNat (8*m)<H := by
    change W0+Int.ofNat (8*m)<W0+Int.ofNat ((k+10+2)*m)-2
    omega
  have mirrorLt : z<H := hiW.trans_lt mirrorBound
  have update : texEpochLaneGuideRead G hg ((run bank seed paid).tapeB z) (Fin.last k)=
    (if z=sign then negative else if z=H ∧ (decide (lane.val+1=k):Bool)=true then false else
      texEpochLaneGuideRead G hg (c.tapeB z) (Fin.last k)) := bSign z loW mirrorLt.le
  rw [ite_eq_right (ne_of_lt signLt),ite_eq_right (fun both=>(ne_of_lt mirrorLt) both.1)] at update
  rw [seedEq,clockEq] at update
  exact update

end TwoTapes.Physical.Preparation
