module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TuranConvex.ManuscriptLatitudeWeightedPlaneEliminateRadial
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set MeasureTheory
open scoped ENNReal
namespace TuranConvex

/-- Actual measured latitude weight, including the ambient dimension two
endpoint singularity. The finite measure is the genuine transverse Haar
chart's weighted latitude marginal, not a separately assumed estimate. -/
public theorem manuscript_actual_latitude_power_intervalIntegrable
    (m : ℕ) :
    IntervalIntegrable (fun y : ℝ => (1-y^2)^(((m:ℝ)-1)/2)) volume (-1) 1 := by
  let J := Ioo (-1:ℝ) 1
  let ν := volume.restrict J
  let k := fun y : ℝ => Real.sqrt (1-y^2)
  let w := fun y : ℝ => (k y)^m/k y
  let ω := ν.withDensity (fun y => ENNReal.ofReal (w y))
  let _ : IsFiniteMeasure ω := manuscript_latitude_angular_measure_finite m
  have hk : Continuous k :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hwM : Measurable w := (hk.measurable.pow_const m).div hk.measurable
  have hwN : 0 ≤ᵐ[ν] w := ae_of_all ν fun y =>
    div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _)
  have hwF : HasFiniteIntegral w ν := by
    rw [hasFiniteIntegral_iff_ofReal hwN]
    have h := measure_lt_top ω univ
    change ν.withDensity (fun y => ENNReal.ofReal (w y)) univ < ∞ at h
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    exact h
  have hwI : Integrable w ν := ⟨hwM.aestronglyMeasurable,hwF⟩
  have hEq : w =ᵐ[ν] (fun y : ℝ => (1-y^2)^(((m:ℝ)-1)/2)) := by
    refine (ae_restrict_mem (show MeasurableSet J from measurableSet_Ioo)).mono fun y hy => ?_
    have hpos : 0 < 1-y^2 := by
      have hh := mul_pos (sub_pos.mpr hy.2) (by linarith only [hy.1] : 0<1+y)
      nlinarith only [hh]
    change (Real.sqrt (1-y^2))^m/Real.sqrt (1-y^2) =
      (1-y^2)^(((m:ℝ)-1)/2)
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hpos.le,
      ← Real.rpow_sub hpos]
    congr 1
    ring
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ)≤1)).2
    (hwI.congr hEq)

end TuranConvex
