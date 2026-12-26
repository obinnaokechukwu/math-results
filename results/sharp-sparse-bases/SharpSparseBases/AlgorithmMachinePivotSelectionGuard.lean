module
public import SharpSparseBases.AlgorithmMachinePivotSelectedColumns
public import SharpSparseBases.AlgorithmMachineWordNonzero
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotSelectedColumns
open SharpSparseBases.Algorithm
open scoped BigOperators
theorem coverage_mono (p:ℚ) (hp:0≤p) (hp1:p≤1) {C:ℕ} (U V:Finset (Fin C)) (h:U⊆V) (cs:List (PivotColumn C)):
    pivotCoverage p U cs≤pivotCoverage p V cs:=by
  unfold pivotCoverage
  apply Finset.sum_le_sum
  intro a ha
  by_cases hU:a∈U
  · simp [hU,h hU]
  · by_cases hV:a∈V
    · simp [hU,hV,(missProb_range p hp hp1 cs a).1]
    · simp [hU,hV]
theorem zero_select {C:ℕ} (p c:ℚ) (hp:0<p) (hp1:p≤1) (U:Finset (Fin C)) (cs:List (PivotColumn C))
    (hz:pivotCoverage p U cs=0):
    pivotSelect p c U cs=List.replicate cs.length false:=by
  induction cs generalizing U c with
  | nil=>rfl
  | cons x xs ih=>
    have hu₁:=pivotCoverage_nonneg p hp.le hp1 (U∪x.2) xs
    have hu₀:=pivotCoverage_nonneg p hp.le hp1 U xs
    have hh:=coverage_mono p hp.le hp1 U (U∪x.2) Finset.subset_union_left xs
    rw [pivotCoverage_branch] at hz
    have hzero:pivotCoverage p (U∪x.2) xs=0:=by
      have hprod:0≤(1-p)*pivotCoverage p U xs:=mul_nonneg (sub_nonneg.mpr hp1) hu₀
      by_contra hn
      have hpos:=mul_pos hp (lt_of_le_of_ne hu₁ (Ne.symm hn))
      linarith
    have hzero':pivotCoverage p U xs=0:=by linarith
    simp [pivotSelect,hzero,ih c U hzero',List.replicate_succ]
theorem false_columns {N:ℕ} (ys:List (Fin N)):
    chosenColumns ys (List.replicate ys.length false)=∅:=by
  induction ys with
  | nil=>rfl
  | cons y ys ih=>simp [chosenColumns,List.replicate_succ,ih]
theorem selected_nonempty_iff {N C:ℕ} (ys:List (Fin N)) (marks:Fin N→Finset (Fin C)) (hn:ys.Nodup)
    (p c w:ℚ) (hp:0<p) (hp1:p≤1) (hc:0≤c) (hw:0≤w):
    let cs:=ys.map fun y=>(w,marks y)
    (chosenColumns ys (pivotSelect p c ∅ cs)).Nonempty↔0<pivotCoverage p ∅ cs:=by
  intro cs
  constructor
  · intro h
    by_contra hz
    have hzero:pivotCoverage p ∅ cs=0:=le_antisymm (le_of_not_gt hz) (pivotCoverage_nonneg p hp.le hp1 ∅ cs)
    rw [zero_select p c hp hp1 ∅ cs hzero,show cs.length=ys.length by simp [cs],false_columns] at h
    exact Finset.not_nonempty_empty h
  · intro h
    have hcs:∀x∈cs,0≤x.1:=by intro x hx;obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx;exact hw
    have hpos:0<((pivotRealized c ∅ cs (pivotSelect p c ∅ cs)).2.card:ℚ):=(pivotSelect_correct p c hp.le hp1 hc ∅ cs hcs h).1
    change 0<((pivotRealized c ∅ (ys.map fun y=>(w,marks y)) (pivotSelect p c ∅ cs)).2.card:ℚ) at hpos
    rw [realized_columns marks w c ∅ ys _ hn] at hpos
    by_contra hz
    have he:chosenColumns ys (pivotSelect p c ∅ cs)=∅:=Finset.not_nonempty_iff_eq_empty.mp hz
    simp [he,pivotMarksOf] at hpos
theorem mask_any {N:ℕ} (S:Finset (Fin N)):
    (Bitmap.mask S).any id=decide S.Nonempty:=by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, id_eq, decide_eq_true_eq, Bitmap.mask, List.mem_ofFn]
  constructor
  · rintro ⟨b,⟨i,hi⟩,hb⟩
    subst b;exact ⟨i,by simpa using hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨true,⟨i,by simp [hi]⟩,rfl⟩
end SharpSparseBases.Algorithm.Binary.PivotSelectedColumns
