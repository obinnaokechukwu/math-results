module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.Jacobian
import TuranConvex.ManuscriptLatitudePlaneUnitCut
import TuranConvex.ManuscriptLatitudePlaneChartJacobian

open Set MeasureTheory

namespace TuranConvex

/-- Genuine measure-preserving form of the actual latitude plane chart.
It retains the exact density on the original open coordinate rectangle,
and its pushforward is Lebesgue on the physical half-disk. -/
public theorem manuscript_latitude_plane_unit_cut_measure :
    let U := Ioo (0:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1
    let V : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.1^2+z.2^2 < 1}
    let F := fun z : ℝ × ℝ => (z.1*z.2,z.1*Real.sqrt (1-z.2^2))
    MeasurePreserving F
      ((volume.restrict U).withDensity (fun z => ENNReal.ofReal (z.1/Real.sqrt (1-z.2^2))))
      (volume.restrict V) := by
  intro U V F
  let μ : Measure (ℝ × ℝ) := volume
  let _ : μ.IsAddHaarMeasure :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hB : BijOn F U V := manuscript_latitude_plane_unit_cut
  have hU : MeasurableSet U := measurableSet_Ioo.prod measurableSet_Ioo
  let A := fderiv ℝ F
  have hR (z : ℝ × ℝ) (h : z ∈ U) :
      HasFDerivAt F (A z) z ∧ |(A z).det| = z.1/Real.sqrt (1-z.2^2) := by
    obtain ⟨B,hB0,_,hB1⟩ := manuscript_latitude_plane_chart_jacobian z.1 z.2 h.1.1 h.2.1 h.2.2
    have hEq : A z = B := hB0.fderiv
    rw [hEq]
    exact ⟨hB0,hB1⟩
  have hA (z : ℝ × ℝ) (hz : z ∈ U) : HasFDerivWithinAt F (A z) U z :=
    (hR z hz).1.hasFDerivWithinAt
  have hJ := map_withDensity_abs_det_fderiv_eq_addHaar μ hU.nullMeasurableSet hA hB.2.1
  have hDens : (fun z : ℝ × ℝ => ENNReal.ofReal |(A z).det|) =ᵐ[μ.restrict U]
      (fun z => ENNReal.ofReal (z.1/Real.sqrt (1-z.2^2))) := by
    filter_upwards [ae_restrict_mem hU] with z hz
    exact congrArg ENNReal.ofReal (hR z hz).2
  rw [withDensity_congr_ae hDens,hB.image_eq] at hJ
  have hC : Continuous F :=
    (continuous_fst.mul continuous_snd).prodMk
      (continuous_fst.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_snd.pow 2))))
  exact ⟨hC.measurable,hJ⟩

end TuranConvex
