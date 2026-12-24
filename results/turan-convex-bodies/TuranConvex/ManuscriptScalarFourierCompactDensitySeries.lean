module
public import TuranConvex.ManuscriptScalarFourierMomentRadius
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory
open scoped ENNReal
open FormalMultilinearSeries

namespace TuranConvex

/-- The actual compact-carrier Fourier integral has its global Taylor
series at zero, with the already verified literal moment coefficients. -/
public theorem manuscript_scalar_fourier_compact_density_series
    (μ : Measure ℝ) (ρ : ℝ → ℂ) (hρ : Integrable ρ μ)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ 1) :
    let f := fun z : ℂ => ∫ x, ρ x * Complex.exp (((-(x:ℂ))*Complex.I)*z) ∂μ
    let c := manuscript_scalar_fourier_moment_coefficient μ ρ
    (∀ z, f z = ofScalarsSum c z) ∧
      HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 ⊤ := by
  let f := fun z : ℂ => ∫ x, ρ x * Complex.exp (((-(x:ℂ))*Complex.I)*z) ∂μ
  let c := manuscript_scalar_fourier_moment_coefficient μ ρ
  let P (x : ℝ) : ℂ := (-(x:ℂ))*Complex.I
  let A := ∫ x, ‖ρ x‖ ∂μ
  have hPnorm (x : ℝ) : ‖P x‖ = |x| := by
    unfold P
    rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hEq (z : ℂ) : f z = ofScalarsSum c z := by
    let b (n : ℕ) : ℝ := ‖z‖^n/(n.factorial:ℝ)
    let F (n : ℕ) (x : ℝ) : ℂ := ρ x * ((P x)^n * (z^n/(n.factorial:ℂ)))
    have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ ‖ρ x‖ * b n := by
      filter_upwards [hsupp] with x hx
      unfold F b
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast, hPnorm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact mul_le_of_le_one_left
        (div_nonneg (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _))
        (pow_le_one₀ (abs_nonneg _) hx)
    have hnormInt (n : ℕ) : Integrable (fun x => ‖ρ x‖ * b n) μ :=
      hρ.norm.mul_const _
    have hInt (n : ℕ) : Integrable (F n) μ := by
      have hcont : Continuous (fun x : ℝ => (P x)^n * (z^n/(n.factorial:ℂ))) := by
        dsimp only [P]
        fun_prop
      exact (hnormInt n).mono' (hρ.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (hbound n)
    have hsum : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) := by
      have hM : Summable (fun n => A * b n) :=
        (Real.summable_pow_div_factorial ‖z‖).mul_left A
      refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg _))
        (fun n => ?_) hM
      have hh := integral_mono_ae (hInt n).norm (hnormInt n) (hbound n)
      rwa [integral_mul_const] at hh
    have hsumPoint (x : ℝ) : (∑' n, F n x) = ρ x * Complex.exp (P x*z) := by
      have hterm (n : ℕ) : F n x = ρ x * ((P x*z)^n/(n.factorial:ℂ)) := by
        change ρ x * ((P x)^n * (z^n/(n.factorial:ℂ))) =
          ρ x * ((P x*z)^n/(n.factorial:ℂ))
        rw [mul_pow (P x) z n, mul_div_assoc]
      simp_rw [hterm]
      rw [tsum_mul_left, Complex.exp_eq_exp_ℂ, (NormedSpace.expSeries_div_hasSum_exp (P x*z)).tsum_eq]
    have htermInt (n : ℕ) : (∫ x, F n x ∂μ) = c n * z^n := by
      unfold F c manuscript_scalar_fourier_moment_coefficient P
      simp only [← mul_assoc, integral_mul_const]
      rw [div_mul_eq_mul_div, mul_div_assoc]
    calc
      f z = ∫ x, (∑' n, F n x) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => (hsumPoint x).symm)
      _ = ∑' n, (∫ x, F n x ∂μ) :=
        (integral_tsum_of_summable_integral_norm hInt hsum).symm
      _ = ofScalarsSum c z := by
        rw [ofScalars_sum_eq]
        exact tsum_congr (fun n => (htermInt n).trans (smul_eq_mul _ _).symm)
  refine ⟨hEq, ?_⟩
  have hrad : (ofScalars ℂ c).radius = ⊤ :=
    (manuscript_scalar_fourier_moment_radius_top μ ρ hρ hsupp).2
  have hOn := (ofScalars ℂ c).hasFPowerSeriesOnBall
    (show 0 < (ofScalars ℂ c).radius by rw [hrad]; exact ENNReal.zero_lt_top)
  rw [hrad] at hOn
  have hf : f = (ofScalars ℂ c).sum := funext hEq
  exact (congrArg (fun g : ℂ → ℂ => HasFPowerSeriesOnBall g (ofScalars ℂ c) 0 ⊤) hf).mpr hOn

end TuranConvex
