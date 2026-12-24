module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory

namespace TuranConvex

public theorem manuscript_fiber_norm_integral_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : X → Y → F)
    (hA : Integrable (fun x => ‖∫ y, g x y ∂ν‖) μ)
    (hB : Integrable (fun x => ∫ y, ‖g x y‖ ∂ν) μ) :
    (∫ x, ‖∫ y, g x y ∂ν‖ ∂μ) ≤ ∫ x, ∫ y, ‖g x y‖ ∂ν ∂μ := by
  exact integral_mono hA hB (fun x => norm_integral_le_integral_norm (g x))

end TuranConvex
