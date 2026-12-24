module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_one_add_sum_le_prod_one_add
    {ι : Type*} (s : Finset ι) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    1 + ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 + u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hS : 0 ≤ ∑ j ∈ s, u j := Finset.sum_nonneg fun j _ => hu j
    calc
      _ ≤ (1 + u i) * (1 + ∑ j ∈ s, u j) := by
        nlinarith [mul_nonneg (hu i) hS]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by linarith [hu i])

public theorem manuscript_linear_growth_absorbed_by_product
    {ι : Type*} (s : Finset ι) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (t : ℝ) (ht : 0 ≤ t) :
    1 + t + ∑ i ∈ s, u i ≤ (1 + t) * ∏ i ∈ s, (1 + u i) := by
  have hS : 0 ≤ ∑ j ∈ s, u j := Finset.sum_nonneg fun j _ => hu j
  calc
    _ ≤ (1 + t) * (1 + ∑ j ∈ s, u j) := by
      nlinarith [mul_nonneg ht hS]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (manuscript_one_add_sum_le_prod_one_add s u hu) (by linarith)

end TuranConvex
