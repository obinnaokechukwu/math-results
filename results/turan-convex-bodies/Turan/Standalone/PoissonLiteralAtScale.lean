module
public import Turan.Standalone.PoissonEuclideanNormalized

namespace TuranLiteralPoisson

public theorem manuscript_poisson_test_forward_at_scale
    {d : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    TuranConvex.compareShapeVariation_manuscriptLiteralFourier
      (fun ξ : EuclideanSpace ℝ (Fin d) => (weight (poissonScale n) ξ : ℂ)) x =
      (((2 * Real.pi)^d *
        (((poissonScale n)^d)⁻¹ * unitDensity ((poissonScale n)⁻¹ • x)) : ℝ) : ℂ) :=
  @weight_fourier_normalized d (poissonScale n) (poissonScale_pos_tendsto.1 n) x

end TuranLiteralPoisson
