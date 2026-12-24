module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

public section
open scoped BigOperators

namespace TuranConvex

/-- Coordinate-plane derivative bounds recover every coordinate of the
original tangent gradient on a unit sphere. -/
theorem compareShapeVariation_tangentWedge_coordinateBound
    {ι : Type*} [Fintype ι] (x g : ι → ℝ) (ε : ℝ)
    (hx : ∑ k, (x k)^2 = 1) (ht : ∑ k, x k*g k = 0)
    (hcoords : ∀ k, |x k| ≤ 1)
    (hplane : ∀ i k, |x k*g i - x i*g k| ≤ ε) (i : ι) :
    |g i| ≤ (Fintype.card ι : ℝ)*ε := by
  classical
  have hRight (s : Finset ι) (u : ι → ℝ) (c : ℝ) :
      (∑ k ∈ s, u k * c) = (∑ k ∈ s, u k) * c := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, ih, add_mul]
  have hLeft (s : Finset ι) (u : ι → ℝ) (c : ℝ) :
      (∑ k ∈ s, c * u k) = c * (∑ k ∈ s, u k) := by
    simpa only [mul_comm c] using hRight s u c
  let F := fun k => x k*(x k*g i - x i*g k)
  have hrec : ∑ k, F k = g i := by
    calc
      _ = ∑ k, ((x k)^2*g i - x i*(x k*g k)) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp only [F]
        ring
      _ = (∑ k, (x k)^2)*g i - x i*(∑ k, x k*g k) := by
        rw [Finset.sum_sub_distrib, hRight, hLeft]
      _ = _ := by rw [hx,ht,one_mul,mul_zero,sub_zero]
  calc
    _ = |∑ k, F k| := by rw [hrec]
    _ ≤ ∑ k, |F k| := Finset.abs_sum_le_sum_abs F Finset.univ
    _ ≤ ∑ _ : ι, ε := by
      apply Finset.sum_le_sum
      intro k _
      change |x k*(x k*g i-x i*g k)| ≤ ε
      rw [abs_mul]
      simpa only [one_mul] using
        mul_le_mul (hcoords k) (hplane i k) (abs_nonneg _) zero_le_one
    _ = _ := by simp

end TuranConvex
