module
public import Turan.Standalone.PoissonScaledDensityL1Adapter
public import Turan.Standalone.PoissonDensityNonnegative
public import Turan.Standalone.PoissonWeight

open MeasureTheory

namespace TuranLiteralPoisson

public theorem manuscript_poisson_kernel_data_at_scale
    {d : ℕ} :
    Integrable (@unitDensity d) ∧ (∀ x, 0 ≤ @unitDensity d x) ∧
      (∫ x, @unitDensity d x) = 1 ∧
      ∀ n, Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        ((((poissonScale n)^d)⁻¹ * unitDensity ((poissonScale n)⁻¹ • x) : ℝ) : ℂ)) := by
  have hD := @unitDensity_mass d
  refine ⟨hD.1, unitDensity_nonnegative, hD.2, ?_⟩
  intro n
  exact scaledDensity_integrable_complex_from_unit (poissonScale n)
    (poissonScale_pos_tendsto.1 n) hD.1

end TuranLiteralPoisson
