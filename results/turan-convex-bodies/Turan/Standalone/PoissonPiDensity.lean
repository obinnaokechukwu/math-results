module
public import Turan.Standalone.PoissonCauchyMass
public import TuranConvex.CompareShapeVariationFinCoordinateProductIntegral

open MeasureTheory
open scoped BigOperators

namespace TuranLiteralPoisson

@[expose] public noncomputable def unitDensityPi {d : ℕ} (y : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, (1 / (1 + (y i) ^ 2)) / Real.pi

public theorem unitDensityPi_mass {d : ℕ} :
    Integrable (@unitDensityPi d) ∧ (∫ y, @unitDensityPi d y) = 1 := by
  let P : ℝ → ℝ := fun y => (1 / (1 + y ^ 2)) / Real.pi
  have hf (i : Fin d) : Integrable P (volume : Measure ℝ) := cauchy_unit_mass.1
  constructor
  · change Integrable (fun y : Fin d → ℝ => ∏ i : Fin d, P (y i))
      (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
    exact Integrable.compareShapeVariation_fin_nat_prod hf
  · change (∫ y : Fin d → ℝ, ∏ i : Fin d, P (y i)) = 1
    calc
      _ = ∏ _i : Fin d, ∫ y : ℝ, P y :=
        compareShapeVariation_integral_fin_nat_prod_volume_eq_prod (fun _ : Fin d => P)
      _ = 1 := by
        have hP : (∫ y, P y) = 1 := cauchy_unit_mass.2
        simp only [hP, Finset.prod_const_one]
end TuranLiteralPoisson
