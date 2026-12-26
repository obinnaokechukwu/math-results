module

public import FiniteCountAlgebra
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Finite weighting of agreement sets in integers; no ordered-field loader. -/

namespace TwoTapes.WindowList

open scoped BigOperators

/-- Exact integer counting inequality for the actual finite binomial weight
sum. The per-set deterministic weight threshold is an explicit hypothesis;
no assertion about exponential real weights or probabilities is made. -/
theorem nat_weighted_agreement_count_le {n : Nat} (cut : Nat → Prop) (a b c : Nat)
    (hweight : ∀ A : Finset (Fin n), cut A.card → c ≤ a ^ A.card * b ^ (n - A.card)) :
    countWhere (fun A : Finset (Fin n) => cut A.card) * c ≤ (a + b) ^ n := by
  classical
  let s : Finset (Finset (Fin n)) := Finset.univ.filter fun A => cut A.card
  have hcard : countWhere (fun A : Finset (Fin n) => cut A.card) = s.card := calc
    _ = Fintype.card {A : Finset (Fin n) // cut A.card} := countWhere_eq_card _ _
    _ = _ := Fintype.card_subtype _
  calc
    _ = s.card * c := by rw [hcard]
    _ = ∑ _A ∈ s, c := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ ∑ A ∈ s, a ^ A.card * b ^ (n - A.card) := by
      apply Finset.sum_le_sum
      intro A hA
      exact hweight A (Finset.mem_filter.mp hA).2
    _ ≤ ∑ A : Finset (Fin n), a ^ A.card * b ^ (n - A.card) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ => Nat.zero_le _
    _ = _ := by
      simpa only [Fintype.card_fin] using Fintype.sum_pow_mul_eq_add_pow (Fin n) a b

end TwoTapes.WindowList
