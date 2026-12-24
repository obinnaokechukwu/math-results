module
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

open MeasureTheory Set
open scoped ENNReal

namespace TuranConvex

/-- Real-valued mass of a compact body with nonempty interior under the
original locally positive, compact-finite measure. No inner-product,
Fourier or project-level imports are required. -/
public theorem manuscript_compact_body_real_mass_pos
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (μ : Measure E) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (X : Set E) (hX : IsCompact X) (hInt : (interior X).Nonempty) :
    0 < μ.real X := by
  exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior μ hInt).ne'
    (hX.measure_lt_top (μ := μ)).ne

end TuranConvex
