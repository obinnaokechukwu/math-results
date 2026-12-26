module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic

public section

/-! Finite failed-block invoice; local physical cost certification and
the final asymptotic analysis are separate from this aggregation. -/
namespace TwoTapes

open Finset
open scoped BigOperators

theorem weighted_failure_sum {ι : Type*} (nodes : Finset ι) (failed : ι → Bool)
    (energy cost : ι → ℝ) (cap : ℝ)
    (hE : ∀ i ∈ nodes, 0 ≤ energy i)
    (hcap : 0 ≤ cap)
    (hlocal : ∀ i ∈ nodes, failed i = true → cost i ≤ cap * energy i) :
    (∑ i ∈ nodes, if failed i then cost i else 0) ≤ cap * ∑ i ∈ nodes, energy i := by
  revert hE hlocal
  induction nodes using Finset.cons_induction with
  | empty =>
    intro _ _
    simp
  | cons a s ha ih =>
    intro hE hlocal
    have head : (if failed a then cost a else 0) ≤ cap * energy a := by
      have hmem : a ∈ s.cons a ha := Finset.mem_cons_self a s
      by_cases hf : failed a = true
      · simpa [hf] using hlocal a hmem hf
      · simpa [hf] using mul_nonneg hcap (hE a hmem)
    have tail := ih
      (fun i hi => hE i (Finset.mem_cons_of_mem hi))
      (fun i hi hf => hlocal i (Finset.mem_cons_of_mem hi) hf)
    have sumAdd (f : ι → ℝ) :
        (∑ i ∈ s.cons a ha, f i) = f a + ∑ i ∈ s, f i := by
      change (Multiset.map f (Multiset.cons a s.val)).sum =
        f a + (Multiset.map f s.val).sum
      rw [Multiset.map_cons, Multiset.sum_cons]
    rw [sumAdd (fun i => if failed i then cost i else 0), sumAdd energy, mul_add]
    exact add_le_add head tail

end TwoTapes
