module
public import Turan.Standalone.PoissonEuclideanProduct

open MeasureTheory

namespace TuranLiteralPoisson

public theorem manuscript_poisson_test_integrable_at_scale
    {d : ℕ} (n : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (weight (poissonScale n) ξ : ℂ)) :=
  (@weight_fourier_product d (poissonScale n) (poissonScale_pos_tendsto.1 n)
    (0 : EuclideanSpace ℝ (Fin d))).1

end TuranLiteralPoisson
