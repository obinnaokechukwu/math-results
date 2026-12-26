module
public import WindowTexActualFirstMovingWindowStationaryCoordinatesMaterial
public import WindowTexActualInitialLaneNormalizeMovingStepChartsMaterial
public import WindowTexActualSelectedFrameI1RawColumnsMaterial
public import WindowTexActualDetectorSelectedSignedCapture
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Read the actual completed initial-lane invariant at its true physical
endpoint. The initial W semantic chart comes from the actual stationary
columns and the measured signed copies, not from a newly hypothesized window. -/
theorem texActualFirstMovingChartsFromCompletedLaneInvariantMaterial
    {p a b k g r jmode : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g)
    (A1 Dp Bc B0 : Int) (K N m L : Nat) (qAt : Fin k→Nat)
    (entry out : TexActualVirtualRecordMaterial k g) (fit : 2*m≤L)
    (qCast : ∀ l,Int.ofNat (qAt l)=Int.ofNat (2*L)+out.head l-entry.head l)
    (headBound : ∀ l,entry.head l-Int.ofNat m≤out.head l∧out.head l≤entry.head l+Int.ofNat m)
    (usedFit : ∀ l,texActualInitialLaneUsedMaterial L (qAt l)≤m)
    (beforeA : Int→Fin (TexActualSuccessShiftA p a))
    (beforeB : Int→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (x : Configuration (texActualR6OneLaneCountMaterial k) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (actual : Configuration jmode (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (heldA : actual.tapeA=x.tapeA) (heldB : actual.tapeB=x.tapeB)
    (inv : TexActualInitialLaneInvariantMaterial ha0 hN hw ha hA hp hb hB hd hh hr D hg E filler A1 Dp Bc B0 K N m L qAt beforeB k x)
    (comp : TexActualInitialLaneMovingChartsMaterial hN hw ha hA hp D hg A1 Dp Bc K N m L k beforeA beforeB x)
    (station : ∀ i≤4*L,∀ l,texActualSelectedRecordColumnMaterial hp hd hr hg E (beforeB (Dp+Int.ofNat i)) l=
      (out.data l (texActualFixedRecordCoordinate entry L i l),
        decide (texActualFixedRecordCoordinate entry L i l=out.head l))) :
    let W:=Dp+Int.ofNat (4*L+1)
    let A2:=A1+Int.ofNat (K*m)
    let sign:=fun l=>texActualInitialLaneReverseMaterial L (qAt l)
    let used:=fun l=>texActualInitialLaneUsedMaterial L (qAt l)
    (∀ l,used l≤m) ∧
    (0<N → ∀ l:Fin k,∀ i<m,(texEpochIncomingSlotDatum hp E (actual.tapeA (A2+Int.ofNat i)) l).2=decide (i<used l)) ∧
    (∀ l i,i≤6*m → texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (actual.tapeB (W+Int.ofNat i))) l=
      (out.data l (texActualOrientedWindowColumnMaterial (out.head l) m (sign l) i),
       decide (texActualOrientedWindowColumnMaterial (out.head l) m (sign l) i=out.head l))) ∧
    (∀ l,texEpochLaneGuideRead D hg (actual.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l) ∧
    (∀ z,W≤z → z<Bc-2 → texEpochRecordLeftRead hg (actual.tapeB z)=decide (z=W)) ∧
    (∀ i≤6*m,texEpochLaneGuideRead D hg (actual.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) ∧
    (∀ l:Fin k,∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (actual.tapeB z) l.castSucc=false) :=by
  intro W A2 sign used
  refine ⟨usedFit,?_,?_,?_,?_,?_,?_⟩
  · intro ordinary l i hi
    have field:=inv.doneIncoming l l.isLt 0 ordinary i hi
    change texEpochIncomingSlotDatum hp E (x.tapeA (A2+Int.ofNat (0*(K*m)+i))) l=_ at field
    rw [heldA]
    simp only [Nat.zero_mul,Nat.zero_add] at field
    rw [field]
    by_cases active:i<used l
    · rw [ite_eq_left active]
      exact (decide_eq_true active).symm
    · rw [ite_eq_right active]
      exact (decide_eq_false active).symm
  · intro l i hi
    have coord:=texActualFirstMovingWindowStationaryCoordinatesMaterial entry out l Dp L m (qAt l) fit (qCast l) (headBound l) i hi
    obtain ⟨t,ht,address,logicalAddress⟩:=coord
    rw [heldB]
    have copy:=inv.doneWindow l l.isLt i hi
    change texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB (W+Int.ofNat i))) l=
        texActualSelectedRecordColumnMaterial hp hd hr hg E
          (beforeB (texWindowTemplateBAddress (sign l) (texActualInitialLaneTrailingAtMaterial Dp m L (qAt l)) i)) l at copy
    rw [copy,address,station t ht l,logicalAddress]
  · intro l
    rw [heldB]
    exact inv.doneSign l l.isLt
  · intro z a b
    rw [heldB]
    exact inv.wLeft z a b
  · intro i hi
    rw [heldB]
    exact inv.wHigh i hi
  · intro l z a b
    rw [heldB]
    exact comp.2.2.1 l z a b

end TwoTapes.Physical.Preparation
