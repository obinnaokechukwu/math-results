module
public import TuranConvex.ManuscriptForwardOrthogonalTest
public import TuranConvex.ManuscriptRealKernelCorrelationOneScaleL2

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_correlation_zero_sequence_of_real_tests
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : MemLp f 2 volume)
    (K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hK : ∀ n, Integrable (fun x => (K n x : ℂ)))
    (hTests : ∀ n η, ∃ g : EuclideanSpace ℝ (Fin d) → ℂ,
      Integrable g ∧ MemLp g 2 volume ∧
      ∀ y, compareShapeVariation_manuscriptLiteralFourier g y =
        ((c * K n (y - η) : ℝ) : ℂ))
    (hOrth : ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, Integrable g → MemLp g 2 volume →
      (∫ y, f y * conj (compareShapeVariation_manuscriptLiteralFourier g y)) = 0) :
    ∀ n, (∫ x, K n x • compareShapeVariation_literalAutocorrelation f x) = 0 := by
  intro n
  refine manuscript_generic_real_kernel_correlation_zero f hf (K n) (hK n) ?_
  intro η
  obtain ⟨g, hg₁, hg₂, hG⟩ := hTests n η
  exact manuscript_forward_orthogonality_to_real_test f g (K n) c hc η hg₁ hg₂ hG hOrth

end TuranConvex
