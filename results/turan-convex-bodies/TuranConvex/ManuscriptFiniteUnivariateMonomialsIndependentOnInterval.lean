module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Basic.Real.Basic

open Set Polynomial
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_finite_univariate_monomials_independent_on_interval
    {m : ℕ} (c : Fin m → ℝ) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ x ∈ Ioo (-ε) ε, (∑ i, c i * x^(i : ℕ)) = 0) :
    c = 0 := by
  let p : Polynomial ℝ := ∑ i : Fin m, Polynomial.monomial (i : ℕ) (c i)
  have hP : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.Ioo_infinite (neg_lt_self hε)).mono ?_
    intro x hx
    change p.eval x = 0
    change (∑ i : Fin m, Polynomial.monomial (i : ℕ) (c i)).eval x = 0
    rw [Polynomial.eval_finsetSum]
    simpa only [Polynomial.eval_monomial] using h x hx
  ext i
  have hCi : p.coeff (i : ℕ) = c i := by
    change (∑ j : Fin m, Polynomial.monomial (j : ℕ) (c j)).coeff (i : ℕ) = c i
    rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single i]
    · exact Polynomial.coeff_monomial_same _ _
    · intro j _ hj
      exact Polynomial.coeff_monomial_of_ne _ (fun he => hj (Fin.ext he.symm))
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  change c i = 0
  rw [← hCi,hP,Polynomial.coeff_zero]

end TuranConvex
