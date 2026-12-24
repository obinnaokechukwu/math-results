module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Trigonometric

open MeasureTheory

namespace TuranConvex

public theorem manuscript_physical_fourier_integral_orthogonal_covariance
    {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (v : EuclideanSpace ℝ (Fin d)) (sgn : ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin d),
      Complex.exp ((↑(sgn * inner ℝ x v) : ℂ) * Complex.I) * f (L x)) =
    (∫ x : EuclideanSpace ℝ (Fin d),
      Complex.exp ((↑(sgn * inner ℝ x (L v)) : ℂ) * Complex.I) * f x) := by
  let F := fun x : EuclideanSpace ℝ (Fin d) =>
    Complex.exp ((↑(sgn * inner ℝ x (L v)) : ℂ) * Complex.I) * f x
  calc
    _ = ∫ x : EuclideanSpace ℝ (Fin d), F (L x) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change Complex.exp ((↑(sgn * inner ℝ x v) : ℂ) * Complex.I) * f (L x) =
          Complex.exp ((↑(sgn * inner ℝ (L x) (L v)) : ℂ) * Complex.I) * f (L x)
        rw [L.inner_map_map x v]
    _ = ∫ x : EuclideanSpace ℝ (Fin d), F x :=
      L.measurePreserving.integral_comp' (f := L.toMeasurableEquiv) F

end TuranConvex
