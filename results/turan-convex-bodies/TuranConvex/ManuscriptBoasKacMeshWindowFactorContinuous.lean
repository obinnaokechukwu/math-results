module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TuranConvex.ManuscriptBoasKacMeshStepSquaredTransform
import TuranConvex.ManuscriptBoasKacRealLinePositivePhaseContinuity

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_boaskac_cell_window_factor_continuous_normalized :
    Continuous manuscript_boaskac_cell_window_factor ∧
      manuscript_boaskac_cell_window_factor 0 = 1 := by
  let f : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator (fun _ => 1)
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Ioc).2
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have H (r : ℝ) : manuscript_boaskac_cell_window_factor r =
      ∫ u : ℝ, f u * Complex.exp ((u*(-r) : ℝ)*Complex.I) := by
    rw [manuscript_boaskac_cell_window_factor, intervalIntegral.integral_of_le zero_le_one,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ (fun u => by
      by_cases hu : u ∈ Ioc (0 : ℝ) 1
      · simp only [f, indicator_of_mem hu, one_mul,mul_neg]
      · simp only [f, indicator_of_notMem hu,zero_mul])
  constructor
  · exact ((manuscript_actual_real_line_positive_phase_continuous f hf).comp continuous_neg).congr
      (fun r => (H r).symm)
  · unfold manuscript_boaskac_cell_window_factor
    simp only [mul_zero,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
    rw [intervalIntegral.integral_const,sub_zero,one_smul]

end TuranConvex
