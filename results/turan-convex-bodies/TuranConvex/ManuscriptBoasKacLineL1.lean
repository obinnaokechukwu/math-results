module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.Complex.Basic

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_boas_kac_line_l1
    (g : ℝ → ℂ) (hg : MemLp g 2 (volume.restrict (Icc (-1 : ℝ) 1))) :
    Integrable g (volume.restrict (Icc (-1 : ℝ) 1)) := by
  let _ : IsFiniteMeasure (volume.restrict (Icc (-1 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr
      (measure_Icc_lt_top (μ := (volume : Measure ℝ)) (a := -1) (b := 1)).ne
  exact MemLp.integrable one_le_two hg

end TuranConvex
