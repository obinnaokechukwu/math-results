module
public import WindowTexActualR6EnlargedCleanGuidedStartupIndexedChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact contiguous physical W corridor from the genuinely
authored indexed short-pair fields. Logical lane guides
are clear on the entire interval except the dedicated
extra high guide at W+6m. No global chart is extrapolated
from the two endpoint cells. -/
theorem texActualEnlargedPlacementGuideIntervalChartMaterial {b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g)
    (tape : Int→Fin (TexEpochRecordGuideSize g*b)) (W : Int) (n m : Nat) (mp : 0<m) :
    let B0:=W+Int.ofNat ((n+1)*m-1)
    (∀ j≤n,∀ i<m,j*m+i<(n+1)*m-1 →
      let z:=W+Int.ofNat (j*m+i)
      texEpochRecordLeftRead hg (tape z)=decide (j=0 ∧ i=0) ∧
      (∀ l,texEpochLaneGuideRead D hg (tape z) l=decide (l=Fin.last k ∧ j=6 ∧ i=0)) ∧
      texEpochMirrorHighMarker D hg (tape z)=false) →
    ∀ z,W≤z→z<B0→
      texEpochRecordLeftRead hg (tape z)=decide (z=W) ∧
      (∀ l,texEpochLaneGuideRead D hg (tape z) l=decide (l=Fin.last k ∧ z=W+Int.ofNat (6*m))) ∧
      texEpochMirrorHighMarker D hg (tape z)=false := by
  intro B0 indexed z lo hi
  let o:=(z-W).toNat
  let j:=o/m
  let i:=o%m
  have oz : Int.ofNat o=z-W := Int.toNat_of_nonneg (by omega)
  have addr : z=W+Int.ofNat o := by rw [oz]; omega
  have split : j*m+i=o := by
    dsimp [j,i]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod o m
  have hi' : i<m := Nat.mod_lt _ mp
  have small : o<(n+1)*m-1 := by
    rw [addr] at hi
    change W+Int.ofNat o<W+Int.ofNat ((n+1)*m-1) at hi
    exact Int.ofNat_lt.mp (Int.lt_of_add_lt_add_left hi)
  have hj : j≤n := by
    by_contra over
    have h:=Nat.mul_le_mul_right m (show n+1≤j by omega)
    omega
  have atCell : z=W+Int.ofNat (j*m+i) := by rw [split]; exact addr
  have bound : j*m+i<(n+1)*m-1 := by rw [split]; exact small
  have chart:=indexed j hj i hi' bound
  have leftIff : (j=0 ∧ i=0) ↔ z=W := by
    constructor
    · intro h
      rw [atCell,h.1,h.2]
      simp
    · intro h
      have coord : W+Int.ofNat (j*m+i)=W+Int.ofNat (0*m+0) := by rw [←atCell,h]; simp
      exact texActualEnlargedPlacementAddressInjectiveMaterial W m j i 0 0 hi' mp coord
  have highIff : (j=6 ∧ i=0) ↔ z=W+Int.ofNat (6*m) := by
    constructor
    · intro h
      rw [atCell,h.1,h.2,Nat.add_zero]
    · intro h
      have coord : W+Int.ofNat (j*m+i)=W+Int.ofNat (6*m+0) := by rw [←atCell,h,Nat.add_zero]
      exact texActualEnlargedPlacementAddressInjectiveMaterial W m j i 6 0 hi' mp coord
  change texEpochRecordLeftRead hg (tape (W+Int.ofNat (j*m+i)))=decide (j=0 ∧ i=0) ∧
    (∀ l,texEpochLaneGuideRead D hg (tape (W+Int.ofNat (j*m+i))) l=decide (l=Fin.last k ∧ j=6 ∧ i=0)) ∧
    texEpochMirrorHighMarker D hg (tape (W+Int.ofNat (j*m+i)))=false at chart
  rw [←atCell] at chart
  have leftBool : decide (j=0 ∧ i=0)=decide (z=W) := by
    by_cases h : j=0 ∧ i=0
    · rw [decide_eq_true h,decide_eq_true (leftIff.mp h)]
    · rw [decide_eq_false h,decide_eq_false (fun hz=>h (leftIff.mpr hz))]
  refine ⟨chart.1.trans leftBool,?_,chart.2.2⟩
  intro l
  have equiv : (l=Fin.last k ∧ j=6 ∧ i=0) ↔ (l=Fin.last k ∧ z=W+Int.ofNat (6*m)) :=
    ⟨fun h=>⟨h.1,highIff.mp h.2⟩,fun h=>⟨h.1,highIff.mpr h.2⟩⟩
  apply (chart.2.1 l).trans
  by_cases h : l=Fin.last k ∧ j=6 ∧ i=0
  · rw [decide_eq_true h,decide_eq_true (equiv.mp h)]
  · rw [decide_eq_false h,decide_eq_false (fun hz=>h (equiv.mpr hz))]

end TwoTapes.Physical.Preparation
