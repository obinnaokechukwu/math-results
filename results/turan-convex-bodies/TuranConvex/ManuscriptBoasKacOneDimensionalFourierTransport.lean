module
public import TuranConvex.ManuscriptBoasKacOneDimensionalFourierChart
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory

namespace TuranConvex

public theorem manuscript_one_dimensional_literal_fourier_integral_transport
    (f phase : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 1)) :
    let A := manuscript_one_dimensional_fourier_chart
    (∫ y : EuclideanSpace ℝ (Fin 1), f (A y) * phase (inner ℝ y x)) =
      ∫ t : ℝ, f t * phase (t * A x) := by
  let A := manuscript_one_dimensional_fourier_chart
  let G (t : ℝ) : ℂ := f t * phase (t * A x)
  calc
    _ = ∫ y : EuclideanSpace ℝ (Fin 1), G (A y) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun y => by
        change f (A y) * phase (inner ℝ y x) = f (A y) * phase (A y * A x)
        rw [manuscript_one_dimensional_fourier_chart_inner])
    _ = _ := manuscript_one_dimensional_fourier_chart_volume.integral_comp' G

end TuranConvex
