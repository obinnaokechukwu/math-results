module
public import Turan.Standalone.PoissonPiTransform
public import Turan.Standalone.PoissonCoordinatePhase
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing

open MeasureTheory
open scoped BigOperators

namespace TuranLiteralPoisson

public theorem weight_fourier_product {d : ℕ} (a : ℝ) (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (weight a ξ : ℂ)) ∧
    TuranConvex.compareShapeVariation_manuscriptLiteralFourier
      (fun ξ : EuclideanSpace ℝ (Fin d) => (weight a ξ : ℂ)) x =
      ∏ i : Fin d, ((2 * a / (a ^ 2 + (x i) ^ 2) : ℝ) : ℂ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let q := poissonCoordinates d
  have hq := poissonCoordinates_measurePreserving d
  have h₀ : Integrable (fun ξ : E => poissonPiIntegrand a (q 0) (q ξ)) :=
    hq.integrable_comp_of_integrable (poissonPiIntegrand_integral a ha (q 0)).1
  constructor
  · apply h₀.congr
    exact ae_of_all _ fun ξ => by
      simpa only [inner_zero_right, neg_zero, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, one_mul] using (poisson_phase_in_coordinates a ξ (0 : E)).symm
  · unfold TuranConvex.compareShapeVariation_manuscriptLiteralFourier
    simp_rw [poisson_phase_in_coordinates a]
    change (∫ ξ : E, poissonPiIntegrand a (q x) (q ξ)) = _
    exact (hq.integral_comp' (poissonPiIntegrand a (q x))).trans
      (poissonPiIntegrand_integral a ha (q x)).2
end TuranLiteralPoisson
