module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

open MeasureTheory

namespace TuranConvex

@[expose] public noncomputable def manuscript_one_dimensional_fourier_chart :
    EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)

public theorem manuscript_one_dimensional_fourier_chart_volume :
    MeasurePreserving manuscript_one_dimensional_fourier_chart volume volume := by
  exact (measurePreserving_funUnique (volume : Measure ℝ) (Fin 1)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

public theorem manuscript_one_dimensional_fourier_chart_inner
    (x y : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ x y = manuscript_one_dimensional_fourier_chart x *
      manuscript_one_dimensional_fourier_chart y := by
  change inner ℝ x y = x 0 * y 0
  rw [PiLp.inner_apply, Fin.sum_univ_one, Real.inner_apply]

end TuranConvex
