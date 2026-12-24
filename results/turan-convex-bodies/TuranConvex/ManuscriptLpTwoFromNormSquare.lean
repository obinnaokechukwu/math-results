module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_memLp_two_of_integrable_norm_sq
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} (f : X → F) (hf : AEStronglyMeasurable f μ)
    (hs : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    MemLp f 2 μ := by
  have h₂ : MemLp f 2 μ ↔ Integrable (fun x : X => ‖f x‖ ^ 2) μ := by
    rw [← memLp_one_iff_integrable]
    convert! (memLp_norm_rpow_iff hf two_ne_zero ENNReal.ofNat_ne_top).symm
    · simp
    · rw [div_eq_mul_inv, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  exact h₂.mpr hs

end TuranConvex
