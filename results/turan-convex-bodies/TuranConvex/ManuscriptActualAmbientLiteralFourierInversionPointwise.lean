module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptBoasKacActualFourierInversionAE
import TuranConvex.ManuscriptLiteralFourierMemLpActual
import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded
import Mathlib.Analysis.Real.Sqrt

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_ambient_literal_fourier_inversion_pointwise
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hfC : Continuous f)
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hF₁ : Integrable (compareShapeVariation_manuscriptLiteralFourier f)) :
    ∀ x : EuclideanSpace ℝ (Fin d),
      f x = (↑(((2*Real.pi)^d)⁻¹ : ℝ) : ℂ) *
        ∫ ξ, Complex.exp ((↑(inner ℝ ξ x) : ℂ) * Complex.I) *
          compareShapeVariation_manuscriptLiteralFourier f ξ := by
  let E := EuclideanSpace ℝ (Fin d)
  let F := compareShapeVariation_manuscriptLiteralFourier f
  let a : ℝ := ((Real.sqrt ((2*Real.pi)^d))⁻¹)
  let C : ℂ := (a : ℂ)
  let G := fun x : E => C * F x
  have hG₁ : Integrable G := hF₁.const_mul C
  have hG₂ : MemLp G 2 volume := (manuscript_literal_Fourier_memLp_actual f hf₁ hf₂).const_mul C
  have hAE := manuscript_actual_normalized_literal_fourier_inversion_ae f hf₁ hf₂ hG₁ hG₂
  let g := fun x : E => C * compareShapeVariation_manuscriptLiteralFourier G (-x)
  have hgC : Continuous g :=
    continuous_const.mul ((compareShapeVariation_literalFourier_continuous_bounded G hG₁).1.comp continuous_neg)
  have hEq :
      (fun x : E => C * ∫ ξ : E, Complex.exp ((↑(inner ℝ ξ x) : ℂ) * Complex.I) * G ξ) = g := by
    funext x
    change C * (∫ ξ : E, Complex.exp ((↑(inner ℝ ξ x) : ℂ) * Complex.I) * G ξ) =
      C * compareShapeVariation_manuscriptLiteralFourier G (-x)
    rw [compareShapeVariation_manuscriptLiteralFourier]
    apply congrArg (fun w : ℂ => C*w)
    apply integral_congr_ae
    exact ae_of_all _ (fun ξ => by
      change Complex.exp ((↑(inner ℝ ξ x) : ℂ) * Complex.I) * G ξ =
        Complex.exp ((↑(-inner ℝ ξ (-x)) : ℂ) * Complex.I) * G ξ
      rw [inner_neg_right,neg_neg])
  have hfg : f =ᵐ[volume] g := by
    change f =ᵐ[volume] (fun x : E => C * ∫ ξ : E, Complex.exp ((↑(inner ℝ ξ x) : ℂ)*Complex.I) * G ξ) at hAE
    rwa [hEq] at hAE
  intro x
  have H := congrFun ((hfC.ae_eq_iff_eq volume hgC).1 hfg) x
  have hPhase : g x = C * (∫ ξ : E, Complex.exp ((↑(inner ℝ ξ x) : ℂ) * Complex.I) * G ξ) :=
    (congrFun hEq x).symm
  have hInt : (∫ ξ : E, Complex.exp ((↑(inner ℝ ξ x) : ℂ) * Complex.I) * G ξ) =
      C * ∫ ξ : E, Complex.exp ((↑(inner ℝ ξ x) : ℂ) * Complex.I) * F ξ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ => mul_left_comm _ _ _
  have hC : C*C = (↑(((2*Real.pi)^d)⁻¹ : ℝ) : ℂ) := by
    change (a : ℂ)*(a : ℂ) = _
    rw [← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    change (Real.sqrt ((2*Real.pi)^d))⁻¹ * (Real.sqrt ((2*Real.pi)^d))⁻¹ =
      ((2*Real.pi)^d)⁻¹
    rw [← mul_inv,Real.mul_self_sqrt (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _)]
  rw [H,hPhase,hInt,← mul_assoc,hC]

end TuranConvex
