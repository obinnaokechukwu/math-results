module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptLiteralFourierInversePair
import TuranConvex.LiteralFourierLinearity

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_literalFourier_real_projection_of_even_spectrum
    {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℂ) (hg : Integrable g)
    (hcg : Integrable (fun x => conj (g x)))
    (hEven : Function.Even (compareShapeVariation_manuscriptLiteralFourier g))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    compareShapeVariation_manuscriptLiteralFourier (fun x => ((g x).re : ℂ)) ξ =
      ((compareShapeVariation_manuscriptLiteralFourier g ξ).re : ℂ) := by
  let C := fun x : EuclideanSpace ℝ (Fin d) => conj (g x)
  let K := fun x : EuclideanSpace ℝ (Fin d) =>
    Complex.exp ((↑(-inner ℝ x ξ) : ℂ) * Complex.I)
  have hp := manuscript_literalFourier_conj_positive_phase g ξ
  have hs :
      (∫ x : EuclideanSpace ℝ (Fin d), Complex.exp ((↑(inner ℝ x ξ) : ℂ) * Complex.I) * g x) =
        compareShapeVariation_manuscriptLiteralFourier g (-ξ) := by
    rw [compareShapeVariation_manuscriptLiteralFourier]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change Complex.exp ((↑(inner ℝ x ξ) : ℂ) * Complex.I) * g x =
        Complex.exp ((↑(-inner ℝ x (-ξ)) : ℂ) * Complex.I) * g x
      rw [inner_neg_right, neg_neg]
  have hC : compareShapeVariation_manuscriptLiteralFourier C ξ =
      conj (compareShapeVariation_manuscriptLiteralFourier g ξ) := by
    have H : conj (compareShapeVariation_manuscriptLiteralFourier C ξ) =
        compareShapeVariation_manuscriptLiteralFourier g ξ :=
      hp.trans (hs.trans (hEven ξ))
    have H' := congrArg (fun z : ℂ => conj z) H
    rwa [Complex.conj_conj] at H'
  have ha : compareShapeVariation_manuscriptLiteralFourier (fun x => g x + C x) ξ =
      compareShapeVariation_manuscriptLiteralFourier g ξ +
        compareShapeVariation_manuscriptLiteralFourier C ξ := by
    simpa only [one_mul] using literalFourier_add_const_mul g C hg hcg (1 : ℂ) ξ
  calc
    _ = (2 : ℂ)⁻¹ * compareShapeVariation_manuscriptLiteralFourier (fun x => g x + C x) ξ := by
      change (∫ x : EuclideanSpace ℝ (Fin d), K x * ((g x).re : ℂ)) =
        (2 : ℂ)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d), K x * (g x + C x)
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change K x * ((g x).re : ℂ) = (2 : ℂ)⁻¹ * (K x * (g x + C x))
        rw [Complex.re_eq_add_conj, div_eq_mul_inv]
        change K x * ((g x + C x) * (2 : ℂ)⁻¹) =
          (2 : ℂ)⁻¹ * (K x * (g x + C x))
        rw [← mul_assoc, mul_comm (K x * (g x + C x))]
    _ = _ := by
      rw [ha, hC, Complex.re_eq_add_conj, div_eq_mul_inv, mul_comm ((2 : ℂ)⁻¹)]

end TuranConvex
