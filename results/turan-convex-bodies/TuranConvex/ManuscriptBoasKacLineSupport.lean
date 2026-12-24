module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_boas_kac_line_support
    : ∀ᵐ x ∂(volume.restrict (Icc (-1 : ℝ) 1)), |x| ≤ 1 := by
  exact (ae_restrict_mem measurableSet_Icc).mono (fun _ hx => abs_le.mpr hx)

end TuranConvex
