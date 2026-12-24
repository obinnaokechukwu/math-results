module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory

namespace TuranConvex

public theorem manuscript_real_complex_spectral_gap
    {E : Type*} [MeasurableSpace E] (μ : Measure E) (F G : E → ℂ) (κ : ℝ)
    (hF : ∀ x, (F x).im = 0) (hG : ∀ x, (G x).im = 0) :
    κ * (∫ x, ‖F x-G x‖ ∂μ) = κ * ∫ x, |(F x).re-(G x).re| ∂μ := by
  apply congrArg (fun x : ℝ => κ*x)
  apply integral_congr_ae
  exact ae_of_all μ fun x => by
    change ‖F x-G x‖ = |(F x).re-(G x).re|
    have h : F x-G x = (((F x).re-(G x).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [Complex.sub_re,Complex.ofReal_re]
      · simp only [Complex.sub_im,Complex.ofReal_im,hF x,hG x,sub_zero]
    rw [h,Complex.norm_real,Real.norm_eq_abs]

end TuranConvex
