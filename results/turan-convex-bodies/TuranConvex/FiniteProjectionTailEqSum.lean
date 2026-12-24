module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

open scoped BigOperators

namespace TuranConvex

/-- The projection tail is precisely the sum of the orthogonal strata
strictly above the projection's level, including the terminal zero tail. -/
public theorem finite_projection_tail_eq_sum
    {V : Type*} [AddCommGroup V] (y p : ℕ → V)
    (hSum : ∀ n, (∑ i∈Finset.range (n+1),p i)=y n) :
    ∀ r j : ℕ, j≤r →
      (∑ m∈Finset.range (r+1),if j<m then p m else 0)=y r-y j := by
  have hStep (r : ℕ) : y (r+1)=y r+p (r+1) := by
    rw [← hSum (r+1),Finset.sum_range_succ,hSum r]
  intro r
  induction r with
  | zero =>
    intro j hj
    have hj0 : j=0 := Nat.eq_zero_of_le_zero hj
    subst j
    simp
  | succ r ih =>
    intro j hj
    by_cases h:j=r+1
    · subst j
      rw [sub_self]
      apply Finset.sum_eq_zero
      intro m hm
      have hle : m≤r+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      simp only [ite_eq_right (Nat.not_lt.mpr hle)]
    · have hjr : j≤r := Nat.le_of_lt_succ (lt_of_le_of_ne hj h)
      rw [Finset.sum_range_succ,ih j hjr,ite_eq_left (Nat.lt_succ_of_le hjr),hStep]
      abel

end TuranConvex
