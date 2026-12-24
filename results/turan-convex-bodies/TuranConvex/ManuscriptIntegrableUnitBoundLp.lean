module
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory

namespace TuranConvex

public theorem manuscript_integrable_unit_bound_memLp_two
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X} (f : X → F)
    (hf : Integrable f μ) (hbound : ∀ x, ‖f x‖ ≤ 1) :
    MemLp f 2 μ := by
  have hs : Integrable (fun x : X => ‖f x‖ ^ 2) μ := by
    refine hf.norm.mono' (hf.aestronglyMeasurable.norm.pow 2) ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_of_le_one_right (norm_nonneg _) (hbound x)
  have h₂ : MemLp f 2 μ ↔ Integrable (fun x : X => ‖f x‖ ^ 2) μ := by
    rw [← memLp_one_iff_integrable]
    convert! (memLp_norm_rpow_iff hf.aestronglyMeasurable two_ne_zero
      ENNReal.ofNat_ne_top).symm
    · simp
    · rw [div_eq_mul_inv, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  exact h₂.mpr hs

end TuranConvex
