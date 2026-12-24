module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

open Set

namespace TuranConvex

public theorem manuscript_boas_kac_line_reflection_interval :
    (fun x : ℝ => -x) ⁻¹' Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := by
  ext x
  change ((-1 : ℝ) ≤ -x ∧ -x ≤ 1) ↔ ((-1 : ℝ) ≤ x ∧ x ≤ 1)
  constructor
  · intro h
    exact ⟨by simpa only [neg_neg] using neg_le_neg h.2,
      by simpa only [neg_neg] using neg_le_neg h.1⟩
  · intro h
    exact ⟨by simpa only [neg_neg] using neg_le_neg h.2,
      by simpa only [neg_neg] using neg_le_neg h.1⟩

end TuranConvex
