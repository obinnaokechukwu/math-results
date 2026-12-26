module
public import WindowTexActualSelectedInitialLaneMovingRawControlStepMaterial
public import WindowTexActualSelectedInitialLaneMovingStepReservedGuideAtKnownStopMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The native causal moving step and independently measured raw-control
receipt are on one deterministic fixed physical bank. Exact two-terminal
first-hit uniqueness forces the very same physical clock. -/
theorem texActualSelectedInitialLaneMovingRawControlReservedGuideStepMaterial {p a b k g r : Nat}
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
    (moving : TexActualInitialLaneMovingChartsMaterial hN hw ha hA hp G hg A1 Dp Bc K N m L lane.val beforeA beforeB x)
    (rawHeld : ∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB z)))
    (reservedChart : ∀ z,Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)≤z →
      z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m) →
      texEpochLaneGuideRead G hg (x.tapeB z) (Fin.last k)=decide (z=Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m))) :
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
        (phaseSpliceView (texActualR6LaneEntryMaterial k) (R paid)) ∧
      (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) ((R paid).tapeB z))=
        texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB z))) ∧
      (∀ z,Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)≤z →
        z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m) →
        texEpochLaneGuideRead G hg ((R paid).tapeB z) (Fin.last k)=decide (z=Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m))) := by
  intro order comps back bank
  obtain ⟨paid,paidPos,paidCap,hit,first,visits,nextInv,nextMoving,nextRaw⟩:=
    texActualSelectedInitialLaneMovingRawControlStepMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler
      A1 Bp Dp Bc B0 K N m L s u q kp mp up uScale header Kroom scale parentPose layout room shortHigh
      qCap qFit beforeB stationEnd ownsA ownsB writesA writesB parentA station corridor deposit rect parentB lane x inv beforeA moving rawHeld
  have guideHeld:=texActualSelectedInitialLaneMovingStepReservedGuideAtKnownStopMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler
      A1 Bp Dp Bc B0 K N m L s u q kp mp up uScale header Kroom scale parentPose layout room shortHigh
      qCap qFit beforeB stationEnd ownsA ownsB writesA writesB parentA station corridor deposit rect parentB lane x inv beforeA moving paid hit first
  refine ⟨paid,paidPos,paidCap,hit,first,visits,nextInv,nextMoving,nextRaw,?_⟩
  intro z lo hi
  exact (guideHeld z lo hi).trans (reservedChart z lo hi)

end TwoTapes.Physical.Preparation
