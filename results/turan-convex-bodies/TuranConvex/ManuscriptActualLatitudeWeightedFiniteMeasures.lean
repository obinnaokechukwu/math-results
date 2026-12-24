module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.WithDensity
import TuranConvex.ManuscriptLatitudeWeightedPlaneMeasure
import TuranConvex.ManuscriptLatitudeWeightedPlaneEliminateRadial
import Mathlib.MeasureTheory.Integral.Prod

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace TuranConvex

/-- Both exact true weighted measures in the original physical latitude chart are finite. -/
public theorem manuscript_actual_latitude_weighted_finite_measures (m : ℕ) :
    let V : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.1^2+z.2^2 < 1}
    let η := (volume.restrict V).withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (z.2^m))
    let Y := Ioo (-1:ℝ) 1
    let k := fun y : ℝ => Real.sqrt (1-y^2)
    let β := (volume.restrict Y).withDensity (fun y => ENNReal.ofReal ((k y)^m/k y))
    IsFiniteMeasure β ∧ IsFiniteMeasure η := by
  intro V η Y k β
  let _ : IsFiniteMeasure β := manuscript_latitude_angular_measure_finite m
  let R := Ioo (0:ℝ) 1
  let ρ := (volume.restrict R).withDensity (fun r : ℝ => ENNReal.ofReal (r^(m+1)))
  let F := fun z : ℝ × ℝ => (z.1*z.2,z.1*k z.2)
  let _ : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    show ((volume.restrict R).withDensity (fun r : ℝ => ENNReal.ofReal (r^(m+1)))) univ < ∞
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    calc
      _ ≤ ∫⁻ r : ℝ, (1 : ℝ≥0∞) ∂volume.restrict R := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (show MeasurableSet R from measurableSet_Ioo)] with r hr
        exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ hr.1.le hr.2.le)
      _ = (volume : Measure ℝ) R := by rw [lintegral_const,one_mul,Measure.restrict_apply_univ]
      _ < ∞ := (measure_mono (show R ⊆ Icc (0:ℝ) 1 from Ioo_subset_Icc_self)).trans_lt
        (isCompact_Icc.measure_lt_top)
  have hChartMP : MeasurePreserving F (ρ.prod β) η := manuscript_latitude_weighted_plane_measure m
  have hη : IsFiniteMeasure η := by
    refine ⟨?_⟩
    rw [← hChartMP.map_eq,Measure.map_apply hChartMP.measurable MeasurableSet.univ,preimage_univ]
    exact measure_lt_top _ _
  exact ⟨inferInstance,hη⟩

end TuranConvex
