module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TuranConvex.ManuscriptContinuousFiniteCoefficientsUniformSum
import TuranConvex.ManuscriptActualOneRadialPolynomialProfileUpper

open MeasureTheory Metric Set
open scoped ENNReal BigOperators
namespace TuranConvex

/-- Continuous coefficient families yield a uniformly bounded actual
radial-polynomial profile in the manuscript's normalized H norm,
through the original physical ball and literal Fourier Parseval.
This computes the fixed-reference τ bound, independently of a
strong Taylor remainder or coefficient realization theorem. -/
public theorem manuscript_actual_continuous_radial_coefficients_uniform_profile_norm
    {d : ℕ} (r : ℕ)
    (q : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ)
    (hq : ∀ j, Continuous (fun θ => q θ j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let S := sphere (0:E) 1
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let κ := b*((2*Real.pi)^(d+1))⁻¹
    let P := fun (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e:E))
    ∃ C ≥ 0, ∀ θ : S,
      Real.sqrt (κ*∫ ξ : E, ‖P θ ‖ξ‖‖^2 ∂μ) ≤ C := by
  intro E μ B b S e κ P
  have hbTop : μ B < ∞ := (isCompact_closedBall (0:E) 1).measure_lt_top
  have hb : 0 < b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0:E) zero_lt_one).ne' hbTop.ne
  have he : ‖(e:E)‖ = 1 := mem_sphere_zero_iff_norm.mp e.property
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  obtain ⟨C,hC,hSum⟩ := manuscript_continuous_finite_coefficients_uniform_sum q hq
  refine ⟨C,hC,?_⟩
  intro θ
  exact manuscript_actual_one_radial_polynomial_profile_upper
    (d+1) r (q θ) (e:E) he C hC (hSum θ) hb

end TuranConvex
