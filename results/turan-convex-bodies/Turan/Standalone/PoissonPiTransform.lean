module
public import Turan.Standalone.PoissonFullLine
public import Turan.Standalone.PoissonPiIntegrand
public import TuranConvex.CompareShapeVariationFinCoordinateProductIntegral

open MeasureTheory
open scoped BigOperators

namespace TuranLiteralPoisson


public theorem poissonPiIntegrand_integral {d : ℕ} (a : ℝ) (ha : 0 < a) (z : Fin d → ℝ) :
    Integrable (poissonPiIntegrand a z) ∧
    (∫ y, poissonPiIntegrand a z y) =
      ∏ i : Fin d, ((2 * a / (a ^ 2 + (z i) ^ 2) : ℝ) : ℂ) := by
  have h (i : Fin d) : Integrable (damped1D a (z i)) :=
    (poisson_damped_fourier_one_dimension a (z i) ha).1
  constructor
  · change Integrable (fun y : Fin d → ℝ => ∏ i : Fin d, damped1D a (z i) (y i))
      (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
    exact Integrable.compareShapeVariation_fin_nat_prod h
  · change (∫ y : Fin d → ℝ, ∏ i : Fin d, damped1D a (z i) (y i)) = _
    calc
      _ = ∏ i : Fin d, ∫ t : ℝ, damped1D a (z i) t :=
        compareShapeVariation_integral_fin_nat_prod_volume_eq_prod (fun i : Fin d => damped1D a (z i))
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        exact (poisson_damped_fourier_one_dimension a (z i) ha).2
end TuranLiteralPoisson
