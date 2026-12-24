module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Basic.Complex.Basic

open MeasureTheory Set
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_physical_MemLp2_of_weighted_radial_square_dominator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℂ) (hf : Continuous f) (w : ℝ → ℝ)
    (hw : IntegrableOn (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) • w r) (Ioi 0))
    (hbound : ∀ x : E, ‖f x‖ ^ 2 ≤ w ‖x‖) :
    MemLp f 2 μ := by
  have hW : Integrable (fun x : E => w ‖x‖) μ :=
    (integrable_fun_norm_addHaar μ (f := w)).2 hw
  have hi : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    hW.mono' (hf.norm.pow 2).aestronglyMeasurable (ae_of_all _ (fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg (‖f x‖))]
      exact hbound x))
  have hOne : MemLp (fun x => ‖f x‖ ^ 2) 1 μ := memLp_one_iff_integrable.mpr hi
  apply (memLp_norm_rpow_iff (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞))
    hf.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top).1
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, div_eq_mul_inv,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top] using hOne

end TuranConvex
