module
public import Turan.Standalone.PoissonPiDensity
public import Turan.Standalone.PoissonEuclideanCoordinates

open MeasureTheory
open scoped BigOperators

namespace TuranLiteralPoisson

@[expose] public noncomputable def unitDensity {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, (1 / (1 + (x i) ^ 2)) / Real.pi

public theorem unitDensity_mass {d : ℕ} :
    Integrable (@unitDensity d) ∧ (∫ x, @unitDensity d x) = 1 := by
  let q := poissonCoordinates d
  let P := @unitDensityPi d
  have hq : MeasurePreserving q volume volume := poissonCoordinates_measurePreserving d
  have hP : Integrable P ∧ (∫ y, P y) = 1 := unitDensityPi_mass
  change Integrable (P ∘ q) ∧ (∫ x, P (q x)) = 1
  exact ⟨hq.integrable_comp_of_integrable hP.1, (hq.integral_comp' P).trans hP.2⟩
end TuranLiteralPoisson
