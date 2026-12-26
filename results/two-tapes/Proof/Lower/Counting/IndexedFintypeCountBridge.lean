module

public import MiddleFiniteSumBridge

import FiniteCountAlgebra

@[expose] public section

/-! Reindex exact counts and time sums without the former combined finite G import graph. -/

namespace TwoTapes.WindowList

open TwoTapes.ReplyCutResource
open scoped BigOperators

theorem reindexed_countWhere {Ω : Type} [Fintype Ω] {n : Nat}
    (e : Fin n ≃ Ω) (P : Ω → Prop) :
    indexEventCount (fun i => P (e i)) = countWhere P := by
  classical
  calc
    _ = ∑ i : Fin n, @ite Nat (P (e i)) (Classical.propDecidable (P (e i))) 1 0 := by
      unfold indexEventCount
      exact sumFin_eq_univ _
    _ = ∑ x : Ω, @ite Nat (P x) (Classical.propDecidable (P x)) 1 0 :=
      e.sum_comp (fun x => @ite Nat (P x) (Classical.propDecidable (P x)) 1 0)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one]
      rw [countWhere_eq_card P _, Fintype.card_subtype]

theorem reindexed_time_sum {Ω : Type} [Fintype Ω] {n : Nat}
    (e : Fin n ≃ Ω) (time : Ω → Nat) :
    sumFin (fun i => time (e i)) = ∑ x : Ω, time x := by
  rw [sumFin_eq_univ]
  exact e.sum_comp time

end TwoTapes.WindowList
