module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set

open Filter MeasureTheory Set
open scoped Topology

namespace TuranConvex

public theorem manuscript_Lp2_threshold_error_integral_tendsto_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → ℂ)
    (hf : StronglyMeasurable f) (hf₂ : Integrable (fun x => ‖f x‖^2) μ)
    (e : ℕ → ℝ) (he₀ : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖f x - ({y | e n ≤ ‖f y‖}.indicator f) x‖^2 ∂μ)
      atTop (𝓝 (0 : ℝ)) := by
  let S (n : ℕ) := {x | e n ≤ ‖f x‖}
  let V (n : ℕ) := (S n).indicator f
  have hm (n : ℕ) : MeasurableSet (S n) := measurableSet_le measurable_const hf.norm.measurable
  have H : Tendsto (fun n => ∫ x, ‖f x - V n x‖^2 ∂μ)
      atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖^2) ?_ hf₂ ?_ ?_
    · intro n
      exact ((hf.sub (hf.indicator (hm n))).norm.pow 2).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun x => ?_
      change ‖‖f x - V n x‖^2‖ ≤ ‖f x‖^2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ S n
      · rw [show V n x = f x from indicator_of_mem hx f, sub_self, norm_zero, zero_pow (by decide)]
        exact sq_nonneg _
      · rw [show V n x = 0 from indicator_of_notMem hx f, sub_zero]
    · refine ae_of_all _ fun x => ?_
      have heq : (fun n => ‖f x - V n x‖^2) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
        by_cases hx : f x = 0
        · refine Eventually.of_forall fun n => ?_
          change ‖f x - V n x‖^2 = (0 : ℝ)
          by_cases hm : x ∈ S n
          · rw [show V n x = f x from indicator_of_mem hm f, sub_self, norm_zero, zero_pow (by decide)]
          · rw [show V n x = 0 from indicator_of_notMem hm f, hx, sub_zero, norm_zero, zero_pow (by decide)]
        · filter_upwards [he₀.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))] with n hn
          have hm : x ∈ S n := le_of_lt hn
          rw [show V n x = f x from indicator_of_mem hm f, sub_self, norm_zero, zero_pow (by decide)]
      exact tendsto_const_nhds.congr' heq.symm
  simpa only [V, S, integral_zero] using H

end TuranConvex
