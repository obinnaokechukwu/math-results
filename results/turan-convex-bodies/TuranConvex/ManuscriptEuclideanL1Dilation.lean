module
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

open MeasureTheory

namespace TuranConvex

public theorem manuscript_euclidean_integrable_nonzero_dilation
    {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : Integrable g)
    (a : ℝ) (ha : a ≠ 0) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => g (a • x)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let t : E ≃ᵐ E := (Homeomorph.smul (isUnit_iff_ne_zero.2 ha).unit).toMeasurableEquiv
  have hmap : Integrable g (Measure.map t volume) := by
    change Integrable g (Measure.map (fun x : E => a • x) volume)
    rw [Measure.map_addHaar_smul volume ha]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  exact (integrable_map_equiv t g).mp hmap

end TuranConvex
