module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import TuranConvex.ManuscriptFiniteUnivariateMonomialsIndependentOnInterval
import TuranConvex.ManuscriptBoxMonomialSumSplit

open Set
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_box_monomials_independent
    {d m : ℕ} (c : (Fin d → Fin m) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Ioo (-ε) ε) →
      (∑ α : Fin d → Fin m, c α * ∏ i, (x i)^((α i : Fin m) : ℕ)) = 0) :
    c = 0 := by
  induction d with
  | zero =>
    have H := h (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    simp only [Fintype.prod_empty,mul_one] at H
    funext i
    have hi : (∑ α : Fin 0 → Fin m, c α) = c i := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        exact (hj (Subsingleton.elim j i)).elim
      · intro hni
        exact (hni (Finset.mem_univ i)).elim
    rw [hi] at H
    exact H
  | succ d ih =>
    let D := fun (a : Fin m) (y : Fin d → ℝ) =>
      ∑ β : Fin d → Fin m, c (Fin.cons a β) * ∏ i, (y i)^((β i : Fin m) : ℕ)
    have hD (y : Fin d → ℝ) (hy : ∀ i, y i ∈ Ioo (-ε) ε) :
        (fun a : Fin m => D a y) = 0 := by
      apply manuscript_finite_univariate_monomials_independent_on_interval _ ε hε
      intro x hx
      have hxy : ∀ i, @Fin.cons d (fun _ : Fin (d+1) => ℝ) x y i ∈ Ioo (-ε) ε := by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using hx
        · simpa only [Fin.cons_succ] using hy j
      have H := h (Fin.cons x y) hxy
      rw [manuscript_box_monomial_sum_split c x y] at H
      exact H
    have hc (a : Fin m) : (fun β : Fin d → Fin m => c (Fin.cons a β)) = 0 := by
      apply ih
      intro y hy
      exact congrFun (hD y hy) a
    funext α
    have H := congrFun (hc (α 0)) (Fin.tail α)
    change c (Fin.cons (α 0) (Fin.tail α)) = 0 at H
    rwa [Fin.cons_self_tail] at H

end TuranConvex
