module
public import TuranConvex.ManuscriptPoissonKernelOrthogonality

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_forward_orthogonality_to_real_test
    {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℂ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (hc : c ≠ 0)
    (η : EuclideanSpace ℝ (Fin d)) (hg₁ : Integrable g) (hg₂ : MemLp g 2 volume)
    (hF : ∀ y, compareShapeVariation_manuscriptLiteralFourier g y =
      ((c * K (y - η) : ℝ) : ℂ))
    (hOrth : ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, Integrable g → MemLp g 2 volume →
      (∫ y, f y * conj (compareShapeVariation_manuscriptLiteralFourier g y)) = 0) :
    (∫ y, (K (y - η) : ℂ) * f y) = 0 :=
  manuscript_translated_real_kernel_pairing_of_fourier_orthogonality
    f g K η c hc hF (hOrth g hg₁ hg₂)

end TuranConvex
