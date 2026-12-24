module
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Group.Arithmetic

open Set Metric MeasureTheory
open scoped ENNReal

namespace TuranConvex

/-- A continuous ambient test restricted to normalized cone directions
and the physical open unit ball is integrable, even though normalization
itself need not be continuous at the origin. -/
public theorem manuscript_spherical_cone_test_integrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (f : E → ℂ) (hf : Continuous f) :
    Integrable ((ball (0:E) 1).indicator (fun x : E => f (‖x‖⁻¹ • x))) μ := by
  let B := ball (0:E) 1
  let N := fun x : E => ‖x‖⁻¹ • x
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  have hN : Measurable N := (continuous_norm.measurable.inv).smul measurable_id
  have hNu (x : E) : N x ∈ closedBall (0:E) 1 := by
    rw [mem_closedBall_zero_iff]
    by_cases hx : x = 0
    · simp only [N,hx,smul_zero,norm_zero,zero_le_one]
    · change ‖‖x‖⁻¹ • x‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn hf.continuousOn
  let _ : IsFiniteMeasure (μ.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hc : Integrable (fun _ : E => C) (μ.restrict B) := integrable_const C
  have hI : Integrable (fun x => f (N x)) (μ.restrict B) :=
    hc.mono' (hf.measurable.comp hN).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hC _ (hNu x))
  exact (integrable_indicator_iff hB).2 hI

end TuranConvex
