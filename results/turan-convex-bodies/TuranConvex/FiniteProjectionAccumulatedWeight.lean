module
public import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace TuranConvex

/-- The actual accumulated tail weight through level m is the sum of
the first m−1 positive radial indices, independent of any higher
terminal cutoff; degrees zero and two have zero correction. -/
public theorem finite_projection_accumulated_weight
    {F : Type*} [AddCommMonoid F] (c : ℕ→F) (r m : ℕ) (hm:m≤r) :
    (∑ j∈Finset.range (r+1),if 0<j ∧ j<m then c j else 0)=
      ∑ j∈Finset.range (m-1),c (j+1) := by
  have hTrunc : (∑ j∈Finset.range (r+1),if 0<j ∧ j<m then c j else 0)=
      ∑ j∈Finset.range m,if 0<j then c j else 0 := by
    calc
      _ = ∑ j∈Finset.range m,if 0<j ∧ j<m then c j else 0 := by
        symm
        apply Finset.sum_subset (Finset.range_subset_range.mpr (hm.trans (Nat.le_succ r)))
        intro j _ hj
        have hnj : ¬j<m := fun h=>hj (Finset.mem_range.mpr h)
        rw [ite_eq_right (fun h=>hnj h.2)]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [Finset.mem_range.mp hj]
  rw [hTrunc]
  cases m with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp

end TuranConvex
