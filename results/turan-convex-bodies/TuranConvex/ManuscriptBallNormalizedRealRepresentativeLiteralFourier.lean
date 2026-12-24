module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

open MeasureTheory

namespace TuranConvex

public theorem manuscript_ball_normalized_real_representative_literal_fourier
    {d : ℕ} (g F : EuclideanSpace ℝ (Fin d) → ℂ) (b α : ℝ)
    (hForward : ∀ ξ, (α : ℂ) * compareShapeVariation_manuscriptLiteralFourier g ξ = F ξ)
    (hProj : ∀ ξ, compareShapeVariation_manuscriptLiteralFourier (fun x => ((g x).re : ℂ)) ξ =
      ((compareShapeVariation_manuscriptLiteralFourier g ξ).re : ℂ)) :
    let u := fun x => ((b * α * (g x).re : ℝ) : ℂ)
    ∀ ξ, compareShapeVariation_manuscriptLiteralFourier u ξ = (b : ℂ) * ((F ξ).re : ℂ) := by
  intro u ξ
  let r := fun x : EuclideanSpace ℝ (Fin d) => ((g x).re : ℂ)
  let K := fun x : EuclideanSpace ℝ (Fin d) =>
    Complex.exp ((↑(-inner ℝ x ξ) : ℂ) * Complex.I)
  have hRe : (F ξ).re = α * (compareShapeVariation_manuscriptLiteralFourier g ξ).re := by
    rw [← hForward ξ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    _ = ((b * α : ℝ) : ℂ) * compareShapeVariation_manuscriptLiteralFourier r ξ := by
      change (∫ x : EuclideanSpace ℝ (Fin d), K x * u x) =
        ((b * α : ℝ) : ℂ) * ∫ x : EuclideanSpace ℝ (Fin d), K x * r x
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change K x * ((b * α * (g x).re : ℝ) : ℂ) =
          ((b * α : ℝ) : ℂ) * (K x * r x)
        rw [Complex.ofReal_mul (b * α) (g x).re]
        change K x * (((b * α : ℝ) : ℂ) * r x) =
          ((b * α : ℝ) : ℂ) * (K x * r x)
        ring
    _ = _ := by
      have H := hProj ξ
      change compareShapeVariation_manuscriptLiteralFourier r ξ =
        ((compareShapeVariation_manuscriptLiteralFourier g ξ).re : ℂ) at H
      rw [H, hRe, Complex.ofReal_mul, Complex.ofReal_mul]
      ring

end TuranConvex
