module
public import Turan.Standalone.PoissonLiteralAtScale
public import TuranConvex.ManuscriptRealTestWitnesses

open MeasureTheory

namespace TuranLiteralPoisson

public theorem manuscript_actual_poisson_witnesses_from_domain
    {d : ℕ} :
    let E := EuclideanSpace ℝ (Fin d)
    let W := fun n (x : E) => (weight (poissonScale n) x : ℂ)
    let K := fun n (x : E) => ((poissonScale n)^d)⁻¹ * unitDensity ((poissonScale n)⁻¹ • x)
    (∀ n η, Integrable (TuranConvex.manuscriptLiteralModulate η (W n)) ∧
      MemLp (TuranConvex.manuscriptLiteralModulate η (W n)) 2 volume) →
    ∀ n η, ∃ g : E → ℂ, Integrable g ∧ MemLp g 2 volume ∧
      ∀ y, TuranConvex.compareShapeVariation_manuscriptLiteralFourier g y =
        ((((2 * Real.pi)^d) * K n (y - η) : ℝ) : ℂ) :=
  fun hDomain => TuranConvex.manuscript_real_tests_from_literal_modulations
    (fun n x => (weight (poissonScale n) x : ℂ))
    (fun n x => ((poissonScale n)^d)⁻¹ * unitDensity ((poissonScale n)⁻¹ • x))
    ((2 * Real.pi)^d) hDomain (@manuscript_poisson_test_forward_at_scale d)

end TuranLiteralPoisson
