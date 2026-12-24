module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TuranConvex

/-- Evenizing a monomial of an arbitrary finite degree retains exactly
the even degree terms. This permits an even polynomial function to be
placed in the even restriction filtration without requiring a
coefficientwise parity assumption on its chosen representative. -/
public theorem finite_monomial_evenize
    (d : ℕ) (a : Fin d → ℕ) (x : Fin d → ℝ) :
    ((∏ i, (x i)^(a i))+(∏ i, (-x i)^(a i)))/2 =
      if Even (∑ i, a i) then ∏ i, (x i)^(a i) else 0 := by
  classical
  have hNeg : (∏ i, (-x i)^(a i)) = (-1:ℝ)^(∑ i,a i)*(∏ i, (x i)^(a i)) := by
    calc
      _ = ∏ i : Fin d, ((-1:ℝ)^(a i))*((x i)^(a i)) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [← mul_pow, neg_one_mul]
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hNeg]
  by_cases he : Even (∑ i,a i)
  · rw [ite_eq_left he, he.neg_one_pow]
    ring
  · rw [ite_eq_right he]
    have hh : Odd (∑ i,a i) := Nat.not_even_iff_odd.mp he
    rw [hh.neg_one_pow]
    ring

end TuranConvex
