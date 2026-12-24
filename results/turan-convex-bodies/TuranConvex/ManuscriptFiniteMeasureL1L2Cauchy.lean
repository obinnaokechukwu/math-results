module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.NormNum

open MeasureTheory
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_finite_measure_L1_L2_cauchy
    {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    (μ : Measure E) [IsFiniteMeasure μ] (D : E → F) (hD : MemLp D 2 μ) :
    (∫ x, ‖D x‖ ∂μ) ≤ Real.sqrt (∫ x, ‖D x‖^2 ∂μ) * Real.sqrt (μ.real Set.univ) := by
  have hq : (2 : ℝ).HolderConjugate 2 := by
    norm_num [Real.holderConjugate_iff]
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hA : MemLp (fun x => ‖D x‖) (ENNReal.ofReal (2 : ℝ)) μ := by
    rw [h2]
    exact hD.norm
  have hB : MemLp (fun _ : E => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ := memLp_const 1
  have h :=
    integral_mul_le_Lp_mul_Lq_of_nonneg hq
      (ae_of_all μ (fun x => norm_nonneg (D x)))
      (ae_of_all μ (fun _ : E => zero_le_one)) hA hB
  simpa only [mul_one, one_pow, Real.rpow_two, Real.one_rpow, integral_const,
    smul_eq_mul, ← Real.sqrt_eq_rpow] using h

end TuranConvex
