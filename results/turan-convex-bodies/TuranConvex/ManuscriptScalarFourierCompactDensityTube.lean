module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Trigonometric

open MeasureTheory

namespace TuranConvex

/-- Literal compact-carrier scalar Fourier growth with forward phase
exp(−i x z), in physical frequency units. No density normalization. -/
public theorem manuscript_scalar_fourier_compact_density_tube
    (μ : Measure ℝ) (ρ : ℝ → ℂ) (hρ : Integrable ρ μ)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ 1) (z : ℂ) :
    ‖(∫ x, ρ x * Complex.exp (((-(x:ℂ))*Complex.I)*z) ∂μ)‖ ≤
      (∫ x, ‖ρ x‖ ∂μ)*Real.exp |z.im| := by
  have hpoint (x : ℝ) (hx : |x| ≤ 1) :
      ‖Complex.exp (((-(x:ℂ))*Complex.I)*z)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hreal : (((-(x:ℂ))*Complex.I)*z).re = x*z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hreal]
    calc
      x*z.im ≤ |x*z.im| := le_abs_self _
      _ = |x| * |z.im| := abs_mul _ _
      _ ≤ |z.im| := mul_le_of_le_one_left (abs_nonneg _) hx
  have hbound : ∀ᵐ x ∂μ,
      ‖ρ x * Complex.exp (((-(x:ℂ))*Complex.I)*z)‖ ≤ ‖ρ x‖*Real.exp |z.im| := by
    filter_upwards [hsupp] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hpoint x hx) (norm_nonneg _)
  have h := norm_integral_le_of_norm_le (hρ.norm.mul_const (Real.exp |z.im|)) hbound
  rwa [integral_mul_const] at h

end TuranConvex
