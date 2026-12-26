module
public import WindowTexActualSelectedInitialLaneMovingRawControlReservedGuideStepMaterial
public import WindowTexActualFixedLaneExistentialMeasuredPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual chosen fixed logical lane bank prefix follows causally from one actual initial physical invariant. Every subsequent measured clock and actual physical chart is proved only from the preceding true reached image. The actual full k-lane prefix terminal, visits and exact cost are returned, not assumed. -/
theorem texActualSelectedInitialAllLaneMovingRawControlReservedGuidePrefixMaterial {p a b k g r : Nat}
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
        texEpochLaneGuideRead G hg ((R paid).tapeB z) (Fin.last k)=decide (z=Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m))) ∧ paid≤k*cap := by
  intro order comps back banks g0 g1 launch cap
  let I:=fun n y=>TexActualInitialLaneInvariantMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler A1 Dp Bc B0 K N m L q beforeB n y ∧
    TexActualInitialLaneMovingChartsMaterial hN hw ha hA hp G hg A1 Dp Bc K N m L n beforeA beforeB y ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB z))) ∧
    (∀ z,Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)≤z →
      z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m) →
      texEpochLaneGuideRead G hg (y.tapeB z) (Fin.last k)=decide (z=Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)))
  have step (lane : Fin k) (y : Configuration (texActualR6OneLaneCountMaterial k) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) (h : I lane.val y) :
      ∃ paid,0<paid ∧ paid≤cap ∧
        let R:=run (banks lane) y
        ((R paid).state=g0∨(R paid).state=g1) ∧
        (∀ t<paid,(R t).state≠g0∧(R t).state≠g1) ∧
        (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧ I (lane.val+1) (phaseSpliceView launch (R paid)) :=
    texActualSelectedInitialLaneMovingRawControlReservedGuideStepMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler
      A1 Bp Dp Bc B0 K N m L s u q kp mp up uScale header Kroom scale parentPose layout room shortHigh
      qCap qFit beforeB stationEnd ownsA ownsB writesA writesB parentA station corridor deposit rect parentB lane y h.1 beforeA h.2.1 h.2.2.1 h.2.2.2
  obtain ⟨cost,caps,measured,hit,earlier,visits,both,clock⟩:=
    texActualFixedLaneExistentialMeasuredPrefixMaterial banks g0 g1 launch x ownsA ownsB I cap kp ⟨inv,moving,rawHeld,reservedChart⟩ step
  exact ⟨cost,caps,measured,hit,earlier,visits,both.1,both.2.1,both.2.2.1,both.2.2.2,clock⟩

end TwoTapes.Physical.Preparation
