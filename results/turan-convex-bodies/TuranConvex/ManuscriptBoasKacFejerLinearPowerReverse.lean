module
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Ring

namespace TuranConvex
open Polynomial

public theorem manuscript_fejer_reflect_one_linear_factor
    {K : Type*} [Field K] (a : K) (ha : a ≠ 0) :
    ((X : K[X]) - C a).reflect 1 = C (-a) * (X - C a⁻¹) := by
  rw [reflect_sub, reflect_one_X, reflect_C, pow_one]
  calc
    (1 : K[X]) - C a * X = C (-a) * X - C ((-a) * a⁻¹) := by
      rw [neg_mul, mul_inv_cancel₀ ha, map_neg, map_neg, map_one]
      ring
    _ = C (-a) * (X - C a⁻¹) := by rw [mul_sub, map_mul]

public theorem manuscript_fejer_reflect_power_of_degree_at_most_one
    {K : Type*} [Field K] (L : K[X]) (hL : L.natDegree ≤ 1) (m : ℕ) :
    (L^m).reflect m = (L.reflect 1)^m := by
  induction m with
  | zero => simp only [pow_zero, reflect_one]
  | succ m ih =>
    have hbound : (L^m).natDegree ≤ m := by
      simpa only [mul_one] using natDegree_pow_le_of_le m hL
    calc
      _ = (L^m).reflect m * L.reflect 1 := by
        rw [pow_succ]
        exact reflect_mul _ _ hbound hL
      _ = _ := by rw [ih, ← pow_succ]

end TuranConvex
