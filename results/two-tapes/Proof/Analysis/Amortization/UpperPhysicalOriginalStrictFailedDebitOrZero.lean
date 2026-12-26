module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace TwoTapes.Schedule

/-- Preserve the manuscript's strict failed-charge inequality.
If no actual node failed, the debit is zero. If any failed node
exists, every summand is bounded by the nonnegative common
energy cap, with at least that actual failed summand strict.
This is the strict version of the historical weak weighted sum
used for the final upper inequality. -/
theorem texStrictFailedDebitOrZero {ι : Type}
    (nodes : Finset ι) (failed : ι→Bool) (debit energy weight : ι→ℝ) (cap : ℝ)
    (nonneg : ∀ i∈nodes,0≤energy i) (capNonneg : 0≤cap)
    (weightCap : ∀ i∈nodes,weight i≤cap)
    (strictNode : ∀ i∈nodes,failed i=true→debit i<weight i*energy i) :
    ((∃ i∈nodes,failed i=true) →
      nodes.sum (fun i=>if failed i then debit i else 0)<cap*nodes.sum energy) ∧
    ((∀ i∈nodes,failed i=false)→nodes.sum (fun i=>if failed i then debit i else 0)=0) := by
  constructor
  · rintro ⟨i,hi,hfail⟩
    have point (j : ι) (hj : j∈nodes) :
        (if failed j then debit j else 0)≤cap*energy j := by
      by_cases yes : failed j=true
      · rw [ite_eq_left yes]
        exact (strictNode j hj yes).le.trans (mul_le_mul_of_nonneg_right (weightCap j hj) (nonneg j hj))
      · rw [ite_eq_right yes]
        exact mul_nonneg capNonneg (nonneg j hj)
    have strict : (if failed i then debit i else 0)<cap*energy i := by
      rw [ite_eq_left hfail]
      exact (strictNode i hi hfail).trans_le (mul_le_mul_of_nonneg_right (weightCap i hi) (nonneg i hi))
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum point ⟨i,hi,strict⟩
  · intro none
    apply Finset.sum_eq_zero
    intro i hi
    rw [none i hi]
    rfl

end TwoTapes.Schedule
