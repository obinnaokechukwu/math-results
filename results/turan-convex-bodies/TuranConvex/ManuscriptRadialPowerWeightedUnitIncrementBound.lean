module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

namespace TuranConvex

/-- Pure weighted norm estimate from the actual unit-modulus factor
and its increment bound, retaining the literal real radial power. -/
public theorem manuscript_radial_power_weighted_unit_increment_bound
    (d : ℕ) (r K : ℝ) (u v : ℂ) (hr : 0≤r) (hr₁ : r≤1)
    (hUnit : ‖u‖=1) (hExp : ‖u-v‖≤K*(1-r)) :
    ‖Complex.ofReal (r^d)*u-v‖≤((d:ℝ)+K)*(1-r) := by
  have hPow₁ (n : ℕ) : r^n≤1 := pow_le_one₀ hr hr₁
  have hPow₂ (n : ℕ) : 1-r^n≤(n:ℝ)*(1-r) := by
    induction n with
    | zero => simp only [pow_zero,sub_self,Nat.cast_zero,zero_mul,le_refl]
    | succ n ih =>
      calc
        _ = (1-r^n)+r^n*(1-r) := by rw [pow_succ]; ring
        _ ≤ (n:ℝ)*(1-r)+1*(1-r) :=
          add_le_add ih (mul_le_mul_of_nonneg_right (hPow₁ n) (sub_nonneg.mpr hr₁))
        _ = _ := by rw [Nat.cast_succ]; ring
  have hErr : Complex.ofReal (r^d)*u-v =
      Complex.ofReal (r^d-1)*u+(u-v) := by rw [Complex.ofReal_sub,Complex.ofReal_one]; ring
  rw [hErr]
  calc
    _ ≤ ‖Complex.ofReal (r^d-1)*u‖+‖u-v‖ := norm_add_le _ _
    _ ≤ (d:ℝ)*(1-r)+K * (1-r) := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hUnit,mul_one,
        abs_of_nonpos (sub_nonpos.mpr (hPow₁ d)),neg_sub]
      exact add_le_add (hPow₂ d) hExp
    _ = _ := (add_mul ..).symm

end TuranConvex
