module
public import TuranConvex.ManuscriptEvenMonomialNonzeroOnInnerBall
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_word_product_eq_even_monomial
    {d n N : ℕ} (s : Fin n → Fin d) (α : ManuscriptEvenMultiIndex d N)
    (hIndex : ∀ i, (α.val i : ℕ) = ((Finset.univ : Finset (Fin n)).filter
      (fun j => s j = i)).card) (x : EuclideanSpace ℝ (Fin d)) :
    (∏ j : Fin n, x.ofLp (s j)) = manuscript_even_coordinate_monomial α x := by
  calc
    _ = ∏ i : Fin d, ∏ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => s j = i),
        x.ofLp i := (Finset.prod_fiberwise' Finset.univ s (fun i => x.ofLp i)).symm
    _ = _ := by
      change _ = ∏ i : Fin d, (x.ofLp i)^(α.val i : ℕ)
      simp only [Finset.prod_const,hIndex]

public theorem manuscript_real_euclidean_inner_power_eq_word_sum
    {d : ℕ} (e x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    (inner ℝ e x)^n =
      ∑ s : Fin n → Fin d, (∏ j : Fin n, e.ofLp (s j)) * (∏ j : Fin n, x.ofLp (s j)) := by
  have h : inner ℝ e x = ∑ i : Fin d, (e.ofLp i) * (x.ofLp i) := by
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
  rw [h,Fintype.sum_pow]
  simp only [Finset.prod_mul_distrib]

end TuranConvex
