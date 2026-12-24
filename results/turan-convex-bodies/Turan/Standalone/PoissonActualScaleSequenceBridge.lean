module
public import Turan.Standalone.PoissonLiteralKernelDataAtScale
public import TuranConvex.ManuscriptRealTestZeroSequence

open MeasureTheory
open scoped ComplexConjugate

namespace TuranLiteralPoisson

public theorem manuscript_actual_poisson_correlation_sequence_from_witnesses
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : MemLp f 2 volume) :
    let E := EuclideanSpace ℝ (Fin d)
    let K := fun n (x : E) => ((poissonScale n)^d)⁻¹ * unitDensity ((poissonScale n)⁻¹ • x)
    (∀ n η, ∃ g : E → ℂ, Integrable g ∧ MemLp g 2 volume ∧
      ∀ y, TuranConvex.compareShapeVariation_manuscriptLiteralFourier g y =
        ((((2 * Real.pi)^d) * K n (y - η) : ℝ) : ℂ)) →
    (∀ g : E → ℂ, Integrable g → MemLp g 2 volume →
      (∫ y, f y * conj (TuranConvex.compareShapeVariation_manuscriptLiteralFourier g y)) = 0) →
    ∀ n, (∫ x, K n x • TuranConvex.compareShapeVariation_literalAutocorrelation f x) = 0 :=
  TuranConvex.manuscript_correlation_zero_sequence_of_real_tests f hf
    (fun n x => ((poissonScale n)^d)⁻¹ * unitDensity ((poissonScale n)⁻¹ • x))
    ((2 * Real.pi)^d) (pow_pos (mul_pos zero_lt_two Real.pi_pos) d).ne'
    (@manuscript_poisson_kernel_data_at_scale d).2.2.2

end TuranLiteralPoisson
