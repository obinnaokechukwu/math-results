module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_literalFourier_conj_positive_phase
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    conj (compareShapeVariation_manuscriptLiteralFourier (fun x => conj (f x)) ξ) =
      ∫ x, Complex.exp ((↑(inner ℝ x ξ) : ℂ) * Complex.I) * f x := by
  rw [compareShapeVariation_manuscriptLiteralFourier, ← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change conj (Complex.exp ((↑(-inner ℝ x ξ) : ℂ) * Complex.I) * conj (f x)) =
      Complex.exp ((↑(inner ℝ x ξ) : ℂ) * Complex.I) * f x
    rw [map_mul, ← Complex.exp_conj, Complex.conj_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, neg_mul_neg]

public theorem manuscript_literalFourier_inverse_pair
    {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ, f ξ * conj (compareShapeVariation_manuscriptLiteralFourier g ξ)) =
      ∫ x, conj (compareShapeVariation_manuscriptLiteralFourier (fun ξ => conj (f ξ)) x) *
        conj (g x) := by
  have hfc : Integrable (fun ξ => conj (f ξ)) :=
    hf.norm.mono' (Complex.conjCLE.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (ae_of_all _ fun ξ => le_of_eq (Complex.norm_conj (f ξ)))
  have h := congrArg (fun z : ℂ => conj z)
    (compareShapeVariation_manuscriptLiteralFourier_l1_pairing g (fun ξ => conj (f ξ)) hg hfc)
  rw [← integral_conj, ← integral_conj] at h
  simpa only [map_mul, Complex.conj_conj] using h

end TuranConvex
