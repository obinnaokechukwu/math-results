module
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Norm

open MeasureTheory
open scoped ENNReal
open FormalMultilinearSeries

namespace TuranConvex

/-- Actual Taylor coefficients for the physical exp(−i x z) kernel,
with no 2π rescaling. A positive carrier measure and an integrable
complex density keep atoms and singular measures admissible. -/
@[expose] public noncomputable def manuscript_scalar_fourier_moment_coefficient
    (μ : Measure ℝ) (ρ : ℝ → ℂ) (n : ℕ) : ℂ :=
  (∫ x, ρ x * ((-(x:ℂ))*Complex.I)^n ∂μ) / (n.factorial : ℂ)

/-- The literal compact carrier yields factorial domination, hence an
entire scalar Taylor series. Equality with the integral is a separate
sum/integral interchange. -/
public theorem manuscript_scalar_fourier_moment_radius_top
    (μ : Measure ℝ) (ρ : ℝ → ℂ) (hρ : Integrable ρ μ)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ 1) :
    (∀ n, ‖manuscript_scalar_fourier_moment_coefficient μ ρ n‖ ≤
      (∫ x, ‖ρ x‖ ∂μ) / (n.factorial : ℝ)) ∧
    (ofScalars ℂ (manuscript_scalar_fourier_moment_coefficient μ ρ)).radius = ⊤ := by
  let P (x : ℝ) : ℂ := (-(x:ℂ))*Complex.I
  let A := ∫ x, ‖ρ x‖ ∂μ
  have hPnorm (x : ℝ) : ‖P x‖ = |x| := by
    unfold P
    rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hCoeff (n : ℕ) :
      ‖manuscript_scalar_fourier_moment_coefficient μ ρ n‖ ≤ A/(n.factorial:ℝ) := by
    have hBound : ∀ᵐ x ∂μ, ‖ρ x * (P x)^n‖ ≤ ‖ρ x‖ := by
      filter_upwards [hsupp] with x hx
      rw [norm_mul,norm_pow,hPnorm]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg x) hx)
    have hL : ‖(∫ x, ρ x * (P x)^n ∂μ)‖ ≤ A :=
      norm_integral_le_of_norm_le hρ.norm hBound
    change ‖(∫ x, ρ x * (P x)^n ∂μ) / (n.factorial : ℂ)‖ ≤ A/(n.factorial:ℝ)
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hL (Nat.cast_nonneg _)
  refine ⟨hCoeff,(radius_eq_top_iff_summable_norm _).2 ?_⟩
  intro r
  have hsum : Summable (fun n : ℕ => A*((r:ℝ)^n/(n.factorial:ℝ))) :=
    (Real.summable_pow_div_factorial (r:ℝ)).mul_left A
  apply Summable.of_nonneg_of_le _ _ hsum
  · intro n
    exact mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)
  · intro n
    rw [ofScalars_norm]
    calc
      _ ≤ (A/(n.factorial:ℝ))*(r:ℝ)^n :=
        mul_le_mul_of_nonneg_right (hCoeff n) (pow_nonneg r.coe_nonneg _)
      _ = _ := by rw [div_mul_eq_mul_div, mul_div_assoc]

end TuranConvex
