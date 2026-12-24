module
public import Turan.Standalone.PoissonLiteralWeightL1AtScale
public import Turan.Standalone.PoissonModulatedWeightDomain

open MeasureTheory

namespace TuranLiteralPoisson

public theorem manuscript_actual_poisson_modulated_domain
    {d : ℕ} (n : ℕ) (η : EuclideanSpace ℝ (Fin d)) :
    let W := fun x : EuclideanSpace ℝ (Fin d) => (weight (poissonScale n) x : ℂ)
    let g := TuranConvex.manuscriptLiteralModulate η W
    Integrable g ∧ MemLp g 2 volume :=
  manuscript_modulated_weight_domain (poissonScale n) (poissonScale_pos_tendsto.1 n)
    η (@manuscript_poisson_test_integrable_at_scale d n)

end TuranLiteralPoisson
