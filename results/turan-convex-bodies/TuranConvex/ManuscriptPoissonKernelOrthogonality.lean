module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_translated_real_kernel_pairing_of_fourier_orthogonality
    {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℂ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (η : EuclideanSpace ℝ (Fin d))
    (c : ℝ) (hc : c ≠ 0)
    (hF : ∀ y, compareShapeVariation_manuscriptLiteralFourier g y =
      ((c * K (y - η) : ℝ) : ℂ))
    (hz : (∫ y, f y * conj (compareShapeVariation_manuscriptLiteralFourier g y)) = 0) :
    (∫ y, (K (y - η) : ℂ) * f y) = 0 := by
  have he : (∫ y, f y * conj (compareShapeVariation_manuscriptLiteralFourier g y)) =
      (c : ℂ) * ∫ y, (K (y - η) : ℂ) * f y := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    change f y * conj (compareShapeVariation_manuscriptLiteralFourier g y) =
      (c : ℂ) * ((K (y-η) : ℂ) * f y)
    rw [hF y, Complex.conj_ofReal, Complex.ofReal_mul]
    ac_rfl
  have hc' : (c : ℂ) ≠ 0 := fun h => hc (Complex.ofReal_eq_zero.mp h)
  exact (mul_eq_zero.mp (he.symm.trans hz)).resolve_left hc'

end TuranConvex
