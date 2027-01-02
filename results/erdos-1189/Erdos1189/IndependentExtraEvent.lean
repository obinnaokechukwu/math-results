module
public import Erdos1189.LastDigitProbability

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Appending an independent normalized sample leaves the probability
of every original event unchanged, in particular the common bad
small-code event. -/
theorem independent_extra_event {Z D:Type*} [Fintype Z] [Fintype D]
    (m:Z → ℝ) (d:D → ℝ) (P:Z → Prop) (hd:∑ a:D,d a=1) :
    (∑ z:Z×D,if P z.1 then m z.1*d z.2 else 0)=
      ∑ z:Z,if P z then m z else 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h:P z
  · simp only [h,ite_true,←Finset.mul_sum,hd,mul_one]
  · simp [h]

end Erdos1189
