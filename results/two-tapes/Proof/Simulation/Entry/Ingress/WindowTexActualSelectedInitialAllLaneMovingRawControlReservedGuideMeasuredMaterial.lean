module
public import WindowTexActualSelectedInitialAllLaneMovingRawControlReservedGuidePrefixMaterial
public import WindowTexActualSelectedInitialAllLaneFinal10Material
public import WindowTexActualInitialAllLaneFinal10AppendMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual whole fixed selected physical k-lane bank plus the genuine final10 launch. One real initial invariant gives all causal lane prices and actual final D-high/short chart; the literal two-terminal splice reaches A2,W+m with the same attained tapes and exact summed price. This is the selected complete range8 local measured cut. -/
theorem texActualSelectedInitialAllLaneMovingRawControlReservedGuideMeasuredMaterial {p a b k g r : Nat}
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
        texEpochLaneGuideRead G hg ((R paid).tapeB z) (Fin.last k)=decide (z=Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m))) := by
  intro order comps back launch cap
  obtain ⟨cost,caps,measured,hit,earlier,visits,finalInv,finalMoving,finalRaw,finalReserved,prefixCap⟩:=
    texActualSelectedInitialAllLaneMovingRawControlReservedGuidePrefixMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler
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
  refine ⟨caps,wholeCut,clock,finalInv,finalMoving,finalRaw,finalA,finalB,headA,headB,?_⟩
  intro z loZ hiZ
  have actualB:(R paid).tapeB=prefixOut.tapeB := finalB
  exact (congrArg (fun w=>texEpochLaneGuideRead G hg w (Fin.last k)) (congrFun actualB z)).trans (finalReserved z loZ hiZ)

end TwoTapes.Physical.Preparation
