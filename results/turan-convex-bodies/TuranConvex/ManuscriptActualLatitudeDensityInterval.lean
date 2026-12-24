module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set MeasureTheory
open scoped ENNReal
namespace TuranConvex

/-- Exact conversion of the official Haar-latitude angular measure
to the manuscript's signed integral with exponent (m−1)/2. Endpoints
have zero Lebesgue mass; this includes m=0 (ambient dimension two). -/
public theorem manuscript_actual_latitude_density_eq_rpow_interval
    (m : ℕ) (F : ℝ → ℂ) :
    let Y := Ioo (-1:ℝ) 1
    let k := fun y : ℝ => Real.sqrt (1-y^2)
    let ν := (volume.restrict Y).withDensity (fun y => ENNReal.ofReal ((k y)^m/k y))
    (∫ y, F y ∂ν) =
      ∫ y in (-1:ℝ)..1, Complex.ofReal ((1-y^2)^(((m:ℝ)-1)/2))*F y := by
  intro Y k ν
  let h := fun y : ℝ => Real.toNNReal ((k y)^m/k y)
  have hν : ν=(volume.restrict Y).withDensity (fun y => (h y:ENNReal)) := by
    change (volume.restrict Y).withDensity (fun y => ENNReal.ofReal ((k y)^m/k y)) =
      (volume.restrict Y).withDensity (fun y => (Real.toNNReal ((k y)^m/k y):ENNReal))
    rfl
  have hk : Continuous k := Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hh : Measurable h :=
    measurable_real_toNNReal.comp ((hk.measurable.pow_const m).div hk.measurable)
  rw [hν,integral_withDensity_eq_integral_smul hh,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_
  have h0 : 0 < 1-y^2 := by
    have hw := mul_pos (sub_pos.mpr hy.2) (by linarith only [hy.1] : 0<1+y)
    nlinarith only [hw]
  have h1 : 0 < k y := Real.sqrt_pos.mpr h0
  have hPow : (k y)^m/k y = (1-y^2)^(((m:ℝ)-1)/2) := by
    change (Real.sqrt (1-y^2))^m/Real.sqrt (1-y^2) = _
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul h0.le,
      ← Real.rpow_sub h0]
    congr 1
    ring
  change h y • F y = _
  rw [NNReal.smul_def,Complex.real_smul,show (h y:ℝ)=((k y)^m/k y) from
    Real.coe_toNNReal _ (div_nonneg (pow_nonneg h1.le _) h1.le),hPow]

end TuranConvex
