module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_Lp2_norm_sq_eq_integral
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} (u : Lp F 2 μ) :
    ‖u‖^2 = ∫ x, ‖u x‖^2 ∂μ := by
  let q (x : X) : ℝ := ‖u x‖^2
  have hq : Integrable q μ := MemLp.integrable_norm_pow (p := (2 : ℕ)) (Lp.memLp u) (by decide)
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by simp
  have he : eLpNorm q 1 μ = eLpNorm u 2 μ ^ (2 : ℕ) := by
    have h := eLpNorm_norm_rpow (p := (1 : ℝ≥0∞)) u
      (Lp.aestronglyMeasurable u) (zero_lt_two : (0 : ℝ) < 2)
    rw [one_mul, show ENNReal.ofReal (2 : ℝ) = 2 by simp] at h
    simpa only [q, Real.rpow_two, h2, Real.rpow_natCast, ENNReal.rpow_natCast] using h
  calc
    ‖u‖^2 = (eLpNorm q 1 μ).toReal := by
      rw [he, ENNReal.toReal_pow, Lp.norm_def]
    _ = ∫ x, ‖q x‖ ∂μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hq.aestronglyMeasurable,
        integral_norm_eq_lintegral_eNorm hq.aestronglyMeasurable]
    _ = ∫ x, ‖u x‖^2 ∂μ := integral_congr_ae <|
      ae_of_all _ fun x => Real.norm_of_nonneg (sq_nonneg ‖u x‖)

end TuranConvex
