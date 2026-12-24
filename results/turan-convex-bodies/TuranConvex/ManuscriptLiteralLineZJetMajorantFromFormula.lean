module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_literal_line_Z_jet_majorant_from_formula
    (u : ℂ) (R v : ℕ → ℂ) (A B C : ℝ) (_hC : 0 ≤ C) (n : ℕ)
    (hu : ‖u‖ ≤ A)
    (hR : ∀ i ≤ n, ‖R i‖ ≤ 4^i * B)
    (hv : ∀ i ≤ n, ‖v i‖ ≤ C^i) :
    ‖u + (2 : ℂ)⁻¹ * (∑ i ∈ Finset.range (n+1), (n.choose i : ℂ) * R i * v (n-i))‖ ≤
      A + ‖(2 : ℂ)⁻¹‖ * ((4+C)^n * B) := by
  let T := fun i : ℕ => (n.choose i : ℂ) * R i * v (n-i)
  have hB : 0 ≤ B := (norm_nonneg (R 0)).trans
    (by simpa only [pow_zero,one_mul] using hR 0 (Nat.zero_le n))
  have ht (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      ‖T i‖ ≤ ((4 : ℝ)^i * C^(n-i) * (n.choose i : ℝ)) * B := by
    have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    change ‖(n.choose i : ℂ) * R i * v (n-i)‖ ≤ _
    rw [Complex.norm_mul,Complex.norm_mul,Complex.norm_natCast]
    calc
      _ ≤ (n.choose i : ℝ) * (4^i * B) * C^(n-i) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hR i hi') (Nat.cast_nonneg _))
          (hv (n-i) (Nat.sub_le _ _)) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (by positivity) _) hB))
      _ = _ := by ring
  have hT : ‖∑ i ∈ Finset.range (n+1), T i‖ ≤ (4+C)^n * B := by
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), ‖T i‖ := norm_sum_le _ T
      _ ≤ ∑ i ∈ Finset.range (n+1), ((4 : ℝ)^i * C^(n-i) * (n.choose i : ℝ)) * B :=
        Finset.sum_le_sum ht
      _ = _ := by rw [← Finset.sum_mul, ← add_pow]
  have H := norm_add_le u ((2 : ℂ)⁻¹ * ∑ i ∈ Finset.range (n+1), T i)
  rw [Complex.norm_mul] at H
  exact H.trans (add_le_add hu (mul_le_mul_of_nonneg_left hT (norm_nonneg _)))

end TuranConvex
