module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

open Filter MeasureTheory
open scoped Topology

namespace TuranConvex

public theorem manuscript_bounded_multiplier_L2_error_integral
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℂ) (r : ℕ → X → ℂ) (hf : StronglyMeasurable f)
    (hfi : Integrable (fun x => ‖f x‖^2) μ)
    (hr : ∀ n, StronglyMeasurable (r n)) (hb : ∀ n x, ‖r n x‖ ≤ 1)
    (ht : ∀ x, Tendsto (fun n => r n x) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x, ‖r n x * f x - f x‖ ^ 2 ∂μ) atTop (𝓝 (0 : ℝ)) := by
  have H : Tendsto (fun n => ∫ x, ‖r n x * f x - f x‖ ^ 2 ∂μ)
      atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => 4 * ‖f x‖^2)
    · intro n
      exact ((((hr n).mul hf).sub hf).norm.pow 2).aestronglyMeasurable
    · exact hfi.const_mul 4
    · intro n
      refine ae_of_all _ fun x => ?_
      change ‖‖r n x * f x - f x‖^2‖ ≤ 4 * ‖f x‖^2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h₁ := norm_sub_le (r n x * f x) (f x)
      rw [norm_mul] at h₁
      have h₂ := mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg (f x))
      have h₃ : ‖r n x * f x - f x‖ ≤ 2 * ‖f x‖ := by
        linarith
      calc
        _ ≤ (2 * ‖f x‖)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) h₃ 2
        _ = _ := by ring
    · refine ae_of_all _ fun x => ?_
      have hconst : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)) := tendsto_const_nhds
      have h := (((ht x).mul hconst).sub hconst).norm.pow 2
      simpa only [one_mul, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using h
  simpa only [integral_zero] using H

end TuranConvex
