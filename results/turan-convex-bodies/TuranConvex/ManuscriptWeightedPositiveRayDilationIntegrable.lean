module
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.IntegrableOn

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_weighted_positive_ray_dilation_integrable
    (n : ℕ) (h : ℝ) (hh : 0 < h) (f : ℝ → ℂ)
    (hf : IntegrableOn (fun r : ℝ => r^n • f r) (Ioi 0)) :
    IntegrableOn (fun t : ℝ => t^n • f (h⁻¹ * t)) (Ioi 0) := by
  let F := fun r : ℝ => r^n • f r
  let A := Ioi (0 : ℝ)
  have hfi : Integrable (A.indicator F) :=
    (integrable_indicator_iff measurableSet_Ioi).2 hf
  have hc : h⁻¹ ≠ 0 := (inv_pos.mpr hh).ne'
  let L : ℝ ≃ᵐ ℝ := (Homeomorph.smul (isUnit_iff_ne_zero.2 hc).unit).toMeasurableEquiv
  have hMap : Integrable (A.indicator F) (Measure.map (fun t : ℝ => h⁻¹ • t) volume) := by
    rw [Measure.map_addHaar_smul volume hc, Module.finrank_self, pow_one]
    exact hfi.smul_measure ENNReal.ofReal_ne_top
  have hscaled : Integrable (fun t : ℝ => A.indicator F (h⁻¹ * t)) :=
    (integrable_map_equiv L (A.indicator F)).mp hMap
  have heq : (fun t : ℝ => A.indicator F (h⁻¹ * t)) =
      A.indicator (fun t : ℝ => F (h⁻¹ * t)) := by
    funext t
    by_cases ht : 0 < t
    · have ht' : t ∈ A := ht
      have hp : h⁻¹ * t ∈ A := mul_pos (inv_pos.mpr hh) ht
      rw [indicator_of_mem hp, indicator_of_mem ht']
    · have ht' : t ∉ A := ht
      have hp : h⁻¹ * t ∉ A :=
        not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hh).le (le_of_not_gt ht))
      rw [indicator_of_notMem hp, indicator_of_notMem ht']
  rw [heq] at hscaled
  have hbase : IntegrableOn (fun t : ℝ => F (h⁻¹ * t)) A :=
    (integrable_indicator_iff measurableSet_Ioi).1 hscaled
  have H : IntegrableOn (fun t : ℝ => h^n • F (h⁻¹*t)) A :=
    Integrable.smul (h^n) hbase
  refine IntegrableOn.congr_fun H ?_ measurableSet_Ioi
  intro t _
  change h^n • ((h⁻¹*t)^n • f (h⁻¹*t)) = t^n • f (h⁻¹*t)
  rw [smul_smul, ← mul_pow]
  have hcancel : h * (h⁻¹*t) = t := by
    rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  rw [hcancel]

end TuranConvex
