module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_Lp2_threshold_indicator_domain
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → ℂ)
    (hf : StronglyMeasurable f) (hf₂ : MemLp f 2 μ)
    (e : ℝ) (he : 0 < e) :
    let S := {x | e ≤ ‖f x‖}
    Integrable (S.indicator f) μ ∧ MemLp (S.indicator f) 2 μ := by
  let S := {x | e ≤ ‖f x‖}
  have hm : MeasurableSet S := measurableSet_le measurable_const hf.norm.measurable
  have hsq : Integrable (fun x => ‖f x‖^2) μ :=
    MemLp.integrable_norm_pow (p := (2 : ℕ)) hf₂ (by decide)
  refine ⟨(hsq.const_mul e⁻¹).mono' (hf.aestronglyMeasurable.indicator hm) ?_,
    hf₂.indicator hm.nullMeasurableSet⟩
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    change e ≤ ‖f x‖ at hx
    have h : 1 ≤ e⁻¹ * ‖f x‖ := by
      rw [← div_eq_inv_mul, le_div_iff₀ he, one_mul]
      exact hx
    calc
      ‖f x‖ = 1 * ‖f x‖ := (one_mul _).symm
      _ ≤ (e⁻¹ * ‖f x‖)*‖f x‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = e⁻¹ * ‖f x‖^2 := by rw [pow_two, mul_assoc]
  · rw [indicator_of_notMem hx, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr he.le) (sq_nonneg _)

end TuranConvex
