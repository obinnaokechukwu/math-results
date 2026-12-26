module
public import WindowTexActualSelectedAnyLaneMeasuredLastMirrorRecordLeftMaterial
public import WindowTexActualInitialLaneInvariantStepMaterial
public import WindowTexActualInitialLaneNormalizeMovingStepChartsMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualSelectedInitialLaneMovingRawControlReservedGuideStepMaterial
public import WindowTexActualFixedLaneExistentialMeasuredPrefixMaterial
public import WindowTexActualSelectedInitialAllLaneFinal10Material
public import WindowTexActualInitialAllLaneFinal10AppendMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One actual selected lane step in the fixed all-lane controller.
At the genuinely reached invariant, the real local comparator and
every measured paid phase give the selected literal bank's actual
first terminal and clock. The same endpoint (only retagged to the
next lane entry) satisfies the exact physical/logical invariant.
No future clock or independently elected return is an input. -/
theorem texActualSelectedInitialLaneLastMirrorRecordLeftAtKnownStopMaterial {p a b k g r : Nat}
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
    lane.val+1=k → texEpochRecordLeftRead hg ((R knownPaid).tapeB (Bc-2))=false := by
  intro order comps back bank R knownHit knownFirst
  let c:=phaseSpliceView (0:Fin 13) x
  let q0:=q lane
  let p0:=2*L
  let used:=texActualInitialLaneUsedMaterial L q0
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
  obtain ⟨j,_jCap,j2,_j2Cap,hit,first,left⟩:=
    texActualSelectedAnyLaneMeasuredLastMirrorRecordLeftMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler c rfl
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
  intro last
  have result : texEpochRecordLeftRead hg ((run bank seed paid).tapeB (Bc-2))=false := left last
  rw [seedEq,clockEq] at result
  exact result

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual chosen fixed logical lane bank prefix follows causally from one actual initial physical invariant. Every subsequent measured clock and actual physical chart is proved only from the preceding true reached image. The actual full k-lane prefix terminal, visits and exact cost are returned, not assumed. -/
theorem texActualSelectedInitialAllLaneMovingRawControlReservedGuideMirrorLeftPrefixMaterial {p a b k g r : Nat}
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
    (x : Configuration (texActualR6OneLaneCountMaterial k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (inv : TexActualInitialLaneInvariantMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler A1 Dp Bc B0 K N m L q beforeB 0 x)
    (beforeA : Int→Fin (TexActualSuccessShiftA p a))
    (moving : TexActualInitialLaneMovingChartsMaterial hN hw ha hA hp G hg A1 Dp Bc K N m L 0 beforeA beforeB x)
    (rawHeld : ∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB z)))
    (reservedChart : ∀ z,Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)≤z →
      z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m) →
      texEpochLaneGuideRead G hg (x.tapeB z) (Fin.last k)=decide (z=Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m))) :
    let order:=texActualSelectedAllLaneOrderMaterial G hg hp ha hA hd hh hr E
    let comps:=fun (lane : Fin k) neg=>texActualSelectedAllLaneComponentsMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler neg
    let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexFixedArithFullB p b) hg
    let banks:=fun lane=>texActualSelectedDistinctHighSignedLaneTableMaterial (order lane) (comps lane false) (comps lane true) back
    let g0:=texActualR6LaneForwardStopMaterial k
    let g1:=texActualR6LaneNegativeStopMaterial k
    let launch:=texActualR6LaneEntryMaterial k
    let cap:=(7*K+2*(k+10)+2*k+114)*L
    ∃ cost : Fin k→Nat,
      let T:=texActualSelectedDistinctHighAllLanePrefixTableMaterial kp order (fun j=>comps j false) (fun j=>comps j true) back
      let seed:=texActualFixedLanePrefixSeedMaterial x (k-1)
      let paid:=texActualLaneClockMaterial cost (k-1+1)
      let R:=run T seed
      (∀ j : Fin k,0<cost j ∧ cost j≤cap) ∧
      (∀ j : Fin k,let R:=run (banks j) (texActualLaneStartMaterial banks launch cost x j.val)
        ((R (cost j)).state=g0∨(R (cost j)).state=g1) ∧
        (∀ t<cost j,(R t).state≠g0∧(R t).state≠g1) ∧
        (∀ t≤cost j,ownsA (R t).headA∧ownsB (R t).headB)) ∧
      ((R paid).state=phaseSpliceNewMode (texActualR6OneLaneCountMaterial k*(k-1)) g0∨
       (R paid).state=phaseSpliceNewMode (texActualR6OneLaneCountMaterial k*(k-1)) g1) ∧
      (∀ t<paid,(R t).state≠phaseSpliceNewMode (texActualR6OneLaneCountMaterial k*(k-1)) g0 ∧
        (R t).state≠phaseSpliceNewMode (texActualR6OneLaneCountMaterial k*(k-1)) g1) ∧
      (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧
      TexActualInitialLaneInvariantMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler A1 Dp Bc B0 K N m L q beforeB
        k (phaseSpliceView launch (R paid)) ∧
      TexActualInitialLaneMovingChartsMaterial hN hw ha hA hp G hg A1 Dp Bc K N m L k beforeA beforeB
        (phaseSpliceView launch (R paid)) ∧
      (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) ((R paid).tapeB z))=
        texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB z))) ∧
      (∀ z,Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)≤z →
        z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m) →
        texEpochLaneGuideRead G hg ((R paid).tapeB z) (Fin.last k)=decide (z=Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m))) ∧ texEpochRecordLeftRead hg ((R paid).tapeB (Bc-2))=false ∧ paid≤k*cap := by
  intro order comps back banks g0 g1 launch cap
  let I:=fun n y=>TexActualInitialLaneInvariantMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler A1 Dp Bc B0 K N m L q beforeB n y ∧
    TexActualInitialLaneMovingChartsMaterial hN hw ha hA hp G hg A1 Dp Bc K N m L n beforeA beforeB y ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB z))) ∧
    (∀ z,Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)≤z →
      z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m) →
      texEpochLaneGuideRead G hg (y.tapeB z) (Fin.last k)=decide (z=Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m))) ∧
    (n=k → texEpochRecordLeftRead hg (y.tapeB (Bc-2))=false)
  have step (lane : Fin k) (y : Configuration (texActualR6OneLaneCountMaterial k) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) (h : I lane.val y) :
      ∃ paid,0<paid ∧ paid≤cap ∧
        let R:=run (banks lane) y
        ((R paid).state=g0∨(R paid).state=g1) ∧
        (∀ t<paid,(R t).state≠g0∧(R t).state≠g1) ∧
        (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧ I (lane.val+1) (phaseSpliceView launch (R paid)) := by
    obtain ⟨paid,pos,price,hit,first,visits,base⟩:=
      texActualSelectedInitialLaneMovingRawControlReservedGuideStepMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler
      A1 Bp Dp Bc B0 K N m L s u q kp mp up uScale header Kroom scale parentPose layout room shortHigh
      qCap qFit beforeB stationEnd ownsA ownsB writesA writesB parentA station corridor deposit rect parentB lane y h.1 beforeA h.2.1 h.2.2.1 h.2.2.2.1
    refine ⟨paid,pos,price,hit,first,visits,base.1,base.2.1,base.2.2.1,base.2.2.2,?_⟩
    intro final
    exact texActualSelectedInitialLaneLastMirrorRecordLeftAtKnownStopMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler
      A1 Bp Dp Bc B0 K N m L s u q kp mp up uScale header Kroom scale parentPose layout room shortHigh
      qCap qFit beforeB stationEnd ownsA ownsB writesA writesB parentA station corridor deposit rect parentB lane y h.1 beforeA h.2.1 paid hit first final
  obtain ⟨cost,caps,measured,hit,earlier,visits,both,clock⟩:=
    texActualFixedLaneExistentialMeasuredPrefixMaterial banks g0 g1 launch x ownsA ownsB I cap kp ⟨inv,moving,rawHeld,reservedChart,fun h=>False.elim ((Nat.ne_of_gt kp) h.symm)⟩ step
  exact ⟨cost,caps,measured,hit,earlier,visits,both.1,both.2.1,both.2.2.1,both.2.2.2.1,both.2.2.2.2 rfl,clock⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual whole fixed selected physical k-lane bank plus the genuine final10 launch. One real initial invariant gives all causal lane prices and actual final D-high/short chart; the literal two-terminal splice reaches A2,W+m with the same attained tapes and exact summed price. This is the selected complete range8 local measured cut. -/
theorem texActualSelectedInitialAllLaneMovingRawControlReservedGuideMirrorLeftMeasuredMaterial {p a b k g r : Nat}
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
    (x : Configuration (texActualR6OneLaneCountMaterial k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (inv : TexActualInitialLaneInvariantMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler A1 Dp Bc B0 K N m L q beforeB 0 x)
    (beforeA : Int→Fin (TexActualSuccessShiftA p a))
    (moving : TexActualInitialLaneMovingChartsMaterial hN hw ha hA hp G hg A1 Dp Bc K N m L 0 beforeA beforeB x)
    (rawHeld : ∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB z)))
    (reservedChart : ∀ z,Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)≤z →
      z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m) →
      texEpochLaneGuideRead G hg (x.tapeB z) (Fin.last k)=decide (z=Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m))) :
    let order:=texActualSelectedAllLaneOrderMaterial G hg hp ha hA hd hh hr E
    let comps:=fun (lane : Fin k) neg=>texActualSelectedAllLaneComponentsMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler neg
    let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexFixedArithFullB p b) hg
    let launch:=texActualR6LaneEntryMaterial k
    let cap:=(7*K+2*(k+10)+2*k+114)*L
    ∃ cost : Fin k→Nat,
      let lanePrefix:=texActualSelectedDistinctHighAllLanePrefixTableMaterial kp order (fun l=>comps l false) (fun l=>comps l true) back
      let prefixSeed:=texActualFixedLanePrefixSeedMaterial x (k-1)
      let prefixPaid:=texActualLaneClockMaterial cost (k-1+1)
      let prefixOut:=run lanePrefix prefixSeed prefixPaid
      let Nmode:=texActualR6OneLaneCountMaterial k*(k-1+1)
      let dHigh:=fun w : Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>texEpochLaneGuideRead G hg w (Fin.last k)
      let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
      let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
      let nav:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
      let _last:=texActualFirstMovingLaunch10TableMaterial dHigh lo hi nav
      let lastPaid:=(4*L+1)+(m+m)+(K*m+1)
      let T:=texActualSelectedAllLanePhysicalTableMaterial kp h0 hN hw ha hA hp hb hB hd hh hr G hg E filler
      let seed:=phaseSpliceOldCfg 10 prefixSeed
      let paid:=prefixPaid+lastPaid
      let R:=run T seed
      let stop : Fin (Nmode+10):=⟨Nmode+10-1,by omega⟩
      (∀ j : Fin k,0<cost j∧cost j≤cap) ∧
      TexEpochMeasuredBankCut T seed paid stop ownsA ownsB ∧
      paid≤(k*(7*K+2*(k+10)+2*k+114)+K+6)*L ∧
      TexActualInitialLaneInvariantMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler A1 Dp Bc B0 K N m L q beforeB
        k (phaseSpliceView launch prefixOut) ∧
      TexActualInitialLaneMovingChartsMaterial hN hw ha hA hp G hg A1 Dp Bc K N m L k beforeA beforeB
        (phaseSpliceView launch prefixOut) ∧
      (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (prefixOut.tapeB z))=
        texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB z))) ∧
      (R paid).tapeA=prefixOut.tapeA ∧ (R paid).tapeB=prefixOut.tapeB ∧
      (R paid).headA=A1+Int.ofNat (K*m) ∧ (R paid).headB=Dp+Int.ofNat (4*L+1+m) ∧
      (∀ z,Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)≤z →
        z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m) →
        texEpochLaneGuideRead G hg ((R paid).tapeB z) (Fin.last k)=decide (z=Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m))) ∧
      texEpochRecordLeftRead hg ((R paid).tapeB (Bc-2))=false := by
  intro order comps back launch cap
  obtain ⟨cost,caps,measured,hit,earlier,visits,finalInv,finalMoving,finalRaw,finalReserved,finalLeft,prefixCap⟩:=
    texActualSelectedInitialAllLaneMovingRawControlReservedGuideMirrorLeftPrefixMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler
      A1 Bp Dp Bc B0 K N m L s u q kp mp up uScale header Kroom scale parentPose layout room shortHigh
      qCap qFit beforeB stationEnd ownsA ownsB writesA writesB parentA station corridor deposit rect parentB x inv beforeA moving rawHeld reservedChart
  refine ⟨cost,?_⟩
  intro lanePrefix prefixSeed prefixPaid prefixOut Nmode dHigh lo hi nav last lastPaid T seed paid R stop
  let z:=phaseSpliceView launch prefixOut
  obtain ⟨lastCut,lastClock,lastPose⟩:=texActualSelectedInitialAllLaneFinal10Material h0 hN hw ha hA hp hb hB hd hh hr G hg E filler
    A1 Dp Bc B0 K N m L q kp mp scale Kroom beforeB z finalInv ownsA ownsB
    (fun i h=>(parentA i h).1) (fun z lo hi=>(parentB z lo hi).1)
  have viewEq : phaseSpliceView (0:Fin 10) z=phaseSpliceView (0:Fin 10) prefixOut := rfl
  have nextCut : TexEpochMeasuredBankCut last (phaseSpliceView (0:Fin 10) prefixOut) lastPaid 9 ownsA ownsB := by
    rw [←viewEq]
    exact lastCut
  let g0:=phaseSpliceNewMode (texActualR6OneLaneCountMaterial k*(k-1)) (texActualR6LaneForwardStopMaterial k)
  let g1:=phaseSpliceNewMode (texActualR6OneLaneCountMaterial k*(k-1)) (texActualR6LaneNegativeStopMaterial k)
  have finalPose : run last (phaseSpliceView (0:Fin 10) prefixOut) lastPaid=
      ⟨9,prefixOut.tapeA,prefixOut.tapeB,A1+Int.ofNat (K*m),Dp+Int.ofNat (4*L+1+m)⟩ := by
    rw [←viewEq]
    exact lastPose
  obtain ⟨wholeCut,clock,finalA,finalB,headA,headB⟩:=texActualInitialAllLaneFinal10AppendMaterial lanePrefix last g0 g1
    prefixSeed prefixPaid K k L m (A1+Int.ofNat (K*m)) (Dp+Int.ofNat (4*L+1+m)) ownsA ownsB
    hit earlier visits prefixCap nextCut lastClock finalPose
  refine ⟨caps,wholeCut,clock,finalInv,finalMoving,finalRaw,finalA,finalB,headA,headB,?_,?_⟩
  · intro z loZ hiZ
    have actualB:(R paid).tapeB=prefixOut.tapeB := finalB
    exact (congrArg (fun w=>texEpochLaneGuideRead G hg w (Fin.last k)) (congrFun actualB z)).trans (finalReserved z loZ hiZ)

  · have actualB:(R paid).tapeB=prefixOut.tapeB := finalB
    exact (congrArg (texEpochRecordLeftRead hg) (congrFun actualB (Bc-2))).trans finalLeft

end TwoTapes.Physical.Preparation
