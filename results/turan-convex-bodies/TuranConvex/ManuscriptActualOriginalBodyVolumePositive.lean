module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Basic

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_actual_original_body_volume_positive
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hInt : (interior K).Nonempty) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let μ : Measure E := volume
  obtain ⟨x,hx⟩ := hInt
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hPos : 0 < μ (ball x r) := measure_ball_pos μ x hr
  have hKPos : 0 < μ K := hPos.trans_le (measure_mono hb)
  exact ENNReal.toReal_pos hKPos.ne' (hK.measure_lt_top (μ := μ)).ne

end TuranConvex
