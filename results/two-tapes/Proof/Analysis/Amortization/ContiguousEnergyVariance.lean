module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring.RingNF

public section

/-! The existing scalar variance and equal-child algebra, isolated from analytic imports. -/
namespace TwoTapes

open Finset
open scoped BigOperators

theorem scalar_variance (b : ℕ) (hb : b ≠ 0) (d : ℕ → ℝ) :
    let q := (∑ j ∈ range b, d j) / (b : ℝ)
    (∑ j ∈ range b, (d j - q)^2) =
      (∑ j ∈ range b, (d j)^2) - (∑ j ∈ range b, d j)^2 / (b : ℝ) := by
  dsimp only
  let S := ∑ j ∈ range b, d j
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  calc
    _ = ∑ j ∈ range b, ((d j)^2 - d j * (2 * (S / b)) + (S / b)^2) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul]
      simp only [sum_const, card_range, nsmul_eq_mul]
      change (∑ j ∈ range b, (d j)^2) - S * (2 * (S / b)) + b * (S / b)^2 =
        (∑ j ∈ range b, (d j)^2) - S^2 / b
      field_simp
      ring

theorem equal_child_mass_difference (b : ℕ) (hb : b ≠ 0) (m : ℝ)
    (d : ℕ → ℝ) :
    let q := (∑ j ∈ range b, d j) / (b : ℝ)
    (∑ j ∈ range b, (d j - q)^2) / m =
      (∑ j ∈ range b, (d j)^2) / m - (∑ j ∈ range b, d j)^2 / ((b : ℝ)*m) := by
  dsimp only
  rw [scalar_variance b hb d, sub_div, div_div]

end TwoTapes
