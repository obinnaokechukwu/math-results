module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_boaskac_left_affine_mesh_integral_error
    (N : ℕ) (a δ η : ℝ) (hδ : 0 ≤ δ) (F : ℝ → ℂ) (hF : Continuous F)
    (hη : ∀ j < N, ∀ x ∈ Ioc (a + (j : ℝ)*δ) (a + ((j+1 : ℕ) : ℝ)*δ),
      ‖F (a + (j : ℝ)*δ) - F x‖ ≤ η) :
    ‖(δ : ℂ) * (∑ j ∈ Finset.range N, F (a + (j : ℝ)*δ)) -
        (∫ x in a..a + (N : ℝ)*δ, F x)‖ ≤ (N : ℝ) * (η*δ) := by
  let u (j : ℕ) : ℝ := a+(j : ℝ)*δ
  let E (j : ℕ) : ℂ := (δ : ℂ) * F (u j) - ∫ x in u j..u (j+1), F x
  have hLen (j : ℕ) : u (j+1)-u j = δ := by
    unfold u
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have hInte : ∑ j ∈ Finset.range N, ∫ x in u j..u (j+1), F x =
      ∫ x in a..u N, F x := by
    simpa only [u, Nat.cast_zero, zero_mul,add_zero] using
      (intervalIntegral.sum_integral_adjacent_intervals (a := u) (n := N)
        (fun j _ => hF.intervalIntegrable (u j) (u (j+1))))
  have hCell (j : ℕ) (hj : j ∈ Finset.range N) : ‖E j‖ ≤ η*δ := by
    have H : u j ≤ u (j+1) := sub_nonneg.mp ((hLen j).symm ▸ hδ)
    have hE : E j = ∫ x in u j..u (j+1), F (u j) - F x := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hF.intervalIntegrable _ _),
        intervalIntegral.integral_const, hLen, Complex.real_smul]
    rw [hE]
    have hb : ‖∫ x in u j..u (j+1), F (u j) - F x‖ ≤ η * |u (j+1)-u j| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le H] at hx
      exact hη j (Finset.mem_range.mp hj) x hx
    simpa only [hLen, abs_of_nonneg hδ] using hb
  have hEq : (δ : ℂ) * (∑ j ∈ Finset.range N, F (u j)) -
      (∫ x in a..u N, F x) = ∑ j ∈ Finset.range N, E j := by
    rw [Finset.mul_sum, ← hInte, ← Finset.sum_sub_distrib]
  calc
    _ = ‖∑ j ∈ Finset.range N, E j‖ := congrArg norm hEq
    _ ≤ ∑ j ∈ Finset.range N, ‖E j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, η*δ := Finset.sum_le_sum hCell
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end TuranConvex
