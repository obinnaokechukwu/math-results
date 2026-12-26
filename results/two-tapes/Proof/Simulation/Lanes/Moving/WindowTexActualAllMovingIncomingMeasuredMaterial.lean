module
public import WindowTexActualMovingIncomingPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- All fixed signed logical lanes are actually staged on one
literal compile-time table. The clock and seed of every lane are
obtained causally from the preceding physical image; no chart
for an independently selected next configuration is assumed.
The attained final physical tuple contains the genuine increasing
child record, and all selected logical-left cues are unique. -/
theorem texActualAllMovingIncomingMeasuredMaterial {p a b k r g : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (Aj W limit : Int) (m : Nat) (mp : 0<m) (head : Fin k→Nat) (sign : Fin k→Bool)
    (center : Fin k→Int) (v : TexActualVirtualRecordMaterial k g)
    (base : Configuration (texActualMovingIncomingUniformCountMaterial k) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (hk : 0<k) (entry : base.state=(⟨0,by unfold texActualMovingIncomingUniformCountMaterial; omega⟩ : Fin (texActualMovingIncomingUniformCountMaterial k))) (atA : base.headA=Aj) (atB : base.headB=W+Int.ofNat (6*m))
    (within : ∀ l,2*m≤head l ∧ head l≤4*m)
    (headValue : ∀ l,texActualOrientedWindowColumnMaterial (center l) m (sign l) (head l)=v.head l)
    (wChart : ∀ l i,i≤6*m→texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB (W+Int.ofNat i))) l=
      (v.data l (texActualOrientedWindowColumnMaterial (center l) m (sign l) i),
       decide (texActualOrientedWindowColumnMaterial (center l) m (sign l) i=v.head l)))
    (signChart : ∀ l,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l)
    (shortChart : ∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (base.tapeA (Aj+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m))
    (slotChart : ∀ i≤4*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (base.tapeA (Aj+Int.ofNat i))))=decide (i=0))
    (cap : ∀ i≤4*m,texEpochSlotOneWindowCap (base.tapeA (Aj+Int.ofNat i))=decide (i=4*m))
    (left : ∀ i≤6*m,texEpochRecordLeftRead hg (base.tapeB (W+Int.ofNat i))=decide (i=0))
    (wall : ∀ i≤6*m,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (outsideClean : ∀ (l : Fin k) z,W+Int.ofNat (6*m)<z→z≤limit→texEpochLaneGuideRead D hg (base.tapeB z) l.castSucc=false)
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ i≤4*m,ownsA (Aj+Int.ofNat i) ∧ writesA (Aj+Int.ofNat i))
    (leaseB : ∀ l : Fin k,∀ z,W≤z→z≤W+Int.ofNat (8*m+1+l.val)→ ownsB z)
    (windowGrant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let low := fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
    let high := fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
    let slotLow := fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let _banks := fun j : Fin k=>texActualMovingIncomingPaddedLaneMaterial hp hd hh hr hg D E j low high slotLow
    let q := texActualMovingIncomingUniformCountMaterial k
    let P : Fin q := ⟨q-2,by unfold q texActualMovingIncomingUniformCountMaterial; omega⟩
    let N : Fin q := ⟨q-1,by unfold q texActualMovingIncomingUniformCountMaterial; omega⟩
    let T := texActualAllMovingIncomingTableMaterial hk hp hd hh hr hg D E low high slotLow
    let seed := texActualFixedLanePrefixSeedMaterial base (k-1)
    let cost := fun j : Fin k=>texActualMovingIncomingLaneCostMaterial W m (head j) j.val (sign j)
    let paid := texActualLaneClockMaterial cost k
      let R := run T seed
      let y := R paid
      paid≤k*(44*m+2*k+10) ∧
      (∀ l,0<cost l) ∧
      TexActualMovingIncomingPrefixMaterial hp E D hg
        (⟨0,by unfold q texActualMovingIncomingUniformCountMaterial; omega⟩ : Fin q)
        Aj W limit m head sign v base k
        (phaseSpliceView (⟨0,by unfold q texActualMovingIncomingUniformCountMaterial; omega⟩ : Fin q) y) ∧
      (y.state=phaseSpliceNewMode (q*(k-1)) P ∨ y.state=phaseSpliceNewMode (q*(k-1)) N) ∧
      (∀ t<paid,(R t).state≠phaseSpliceNewMode (q*(k-1)) P ∧ (R t).state≠phaseSpliceNewMode (q*(k-1)) N) ∧
      (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro low high slotLow banks q P N T seed cost paid R y
  let launch : Fin q := ⟨0,by dsimp [q]; unfold texActualMovingIncomingUniformCountMaterial; omega⟩
  let I := TexActualMovingIncomingPrefixMaterial hp E D hg launch Aj W limit m head sign v base
  have initial : I 0 base := texActualMovingIncomingInitialMaterial hp E D hg launch Aj W limit m head sign v base entry atA atB
  have step (j : Fin k) (x : Configuration q (TexActualSuccessShiftA p a) _) (hx : I j.val x) :
      0<cost j ∧
      ((run (banks j) x (cost j)).state=P ∨ (run (banks j) x (cost j)).state=N) ∧
      (∀ t<cost j,(run (banks j) x t).state≠P ∧ (run (banks j) x t).state≠N) ∧
      (∀ t≤cost j,ownsA (run (banks j) x t).headA ∧ ownsB (run (banks j) x t).headB) ∧
      I (j.val+1) (phaseSpliceView launch (run (banks j) x (cost j))) :=
    texActualMovingIncomingAdvanceMaterial hN hw ha hA hp hd hh hr hg D E Aj W limit m mp head sign center v
      base x j hx within headValue wChart signChart shortChart slotChart cap left wall outsideClean
      ownsA ownsB writesA writesB leaseA leaseB windowGrant
  have charts (n : Nat) (hn : n≤k) : I n (texActualLaneStartMaterial banks launch cost base n) := by
    induction n with
    | zero => exact initial
    | succ n ih =>
      have live : n<k := by omega
      let j : Fin k:=⟨n,live⟩
      let x:=texActualLaneStartMaterial banks launch cost base n
      have h := step j x (ih (by omega))
      unfold texActualLaneStartMaterial
      rw [dite_eq_left live]
      exact h.2.2.2.2
  have pos (j : Fin k) : 0<cost j :=
    (step j (texActualLaneStartMaterial banks launch cost base j.val) (charts j.val j.isLt.le)).1
  have measured (j : Fin k) :
      let x:=texActualLaneStartMaterial banks launch cost base j.val
      ((run (banks j) x (cost j)).state=P ∨ (run (banks j) x (cost j)).state=N) ∧
      (∀ t<cost j,(run (banks j) x t).state≠P ∧ (run (banks j) x t).state≠N) ∧
      (∀ t≤cost j,ownsA (run (banks j) x t).headA ∧ ownsB (run (banks j) x t).headB) := by
    let x:=texActualLaneStartMaterial banks launch cost base j.val
    have h := step j x (charts _ j.isLt.le)
    exact ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩
  have capCost (j : Fin k) : cost j≤44*m+2*k+10 := by
    have h := texActualMovingIncomingLaneCostBoundMaterial W m (head j) j.val (sign j) (within j)
    have lim := j.isLt
    change cost j≤44*m+2*j.val+10 at h
    omega
  have clockBound (n : Nat) (hn : n≤k) :
      texActualLaneClockMaterial cost n≤n*(44*m+2*k+10) := by
    induction n with
    | zero => simp [texActualLaneClockMaterial]
    | succ n ih =>
      have live : n<k := by omega
      unfold texActualLaneClockMaterial
      rw [dite_eq_left live]
      calc
        texActualLaneClockMaterial cost n+cost ⟨n,live⟩ ≤ n*(44*m+2*k+10)+(44*m+2*k+10) :=
          Nat.add_le_add (ih (by omega)) (capCost ⟨n,live⟩)
        _ = (n+1)*(44*m+2*k+10) := (Nat.succ_mul n (44*m+2*k+10)).symm
  obtain ⟨pose,hit,early,visits⟩ := texActualFixedLanePrefixMeasuredMaterial banks P N launch cost pos base ownsA ownsB measured
    (k-1) (by omega)
  have lastEq : k-1+1=k := by omega
  have clockEq : texActualLaneClockMaterial cost k=texActualLaneClockMaterial cost (k-1+1) :=
    congrArg (texActualLaneClockMaterial cost) lastEq.symm
  have endPose : y=phaseSpliceNewCfg (q*(k-1))
      (run (banks ⟨k-1,by omega⟩) (texActualLaneStartMaterial banks launch cost base (k-1))
        (cost ⟨k-1,by omega⟩)) := by
    change R (texActualLaneClockMaterial cost k)=_
    rw [clockEq]
    exact pose
  have startEq : texActualLaneStartMaterial banks launch cost base (k-1+1)=texActualLaneStartMaterial banks launch cost base k :=
    congrArg (texActualLaneStartMaterial banks launch cost base) lastEq
  have nextSeed : phaseSpliceView launch y=texActualLaneStartMaterial banks launch cost base k := by
    rw [endPose]
    rw [←startEq]
    rw [texActualLaneStartMaterial,dite_eq_left (by omega : k-1<k)]
    rfl
  refine ⟨clockBound k le_rfl,pos,?_,?_,?_,?_⟩
  · rw [nextSeed]
    exact charts k le_rfl
  · change (R (texActualLaneClockMaterial cost k)).state=phaseSpliceNewMode (q*(k-1)) P ∨
      (R (texActualLaneClockMaterial cost k)).state=phaseSpliceNewMode (q*(k-1)) N
    rw [clockEq]
    exact hit
  · intro t ht
    exact early t (by rw [←clockEq]; exact ht)
  · intro t ht
    exact visits t (by rw [←clockEq]; exact ht)

end TwoTapes.Physical.Preparation
