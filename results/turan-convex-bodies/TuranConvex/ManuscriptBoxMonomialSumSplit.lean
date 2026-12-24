module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_box_monomial_sum_split
    {d m : ℕ} (c : (Fin (d+1) → Fin m) → ℝ) (x : ℝ) (y : Fin d → ℝ) :
    (∑ α : Fin (d+1) → Fin m, c α * ∏ i, (Fin.cons x y i)^((α i : Fin m) : ℕ)) =
      ∑ a : Fin m, (∑ β : Fin d → Fin m, c (Fin.cons a β) * ∏ i, (y i)^((β i : Fin m) : ℕ)) *
        x^(a : ℕ) := by
  let e := Fin.consEquiv (fun _ : Fin (d+1) => Fin m)
  let T := fun α : Fin (d+1) → Fin m => c α * ∏ i, (Fin.cons x y i)^((α i : Fin m) : ℕ)
  calc
    _ = ∑ p : Fin m × (Fin d → Fin m), T (e p) := (e.sum_comp T).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro β _
      change c (Fin.cons a β) * (∏ i, (Fin.cons x y i)^((@Fin.cons d (fun _ : Fin (d+1) => Fin m) a β i : Fin m) : ℕ)) =
        (c (Fin.cons a β) * ∏ i, (y i)^((β i : Fin m) : ℕ)) * x^(a : ℕ)
      rw [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_zero]
      simp only [Fin.cons_succ]
      ring

end TuranConvex
