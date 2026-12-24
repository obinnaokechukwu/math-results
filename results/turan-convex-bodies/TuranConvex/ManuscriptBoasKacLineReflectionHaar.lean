module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_boas_kac_line_reflection_haar :
    MeasurePreserving (fun x : ℝ => -x) (volume : Measure ℝ) volume :=
  by
    simpa only [LinearIsometryEquiv.coe_neg] using
      (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving

end TuranConvex
