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

public theorem manuscript_actual_ambient_literal_fourier_inversion_origin
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hfC : Continuous f)
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hF₁ : Integrable (compareShapeVariation_manuscriptLiteralFourier f)) :
    f 0 = (↑(((2*Real.pi)^d)⁻¹ : ℝ) : ℂ) *
      ∫ ξ, compareShapeVariation_manuscriptLiteralFourier f ξ := by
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
  have ho := congrFun ((hfC.ae_eq_iff_eq volume hgC).1 hfg) (0 : E)
  change f 0 = C * compareShapeVariation_manuscriptLiteralFourier G (-(0 : E)) at ho
  rw [neg_zero,compareShapeVariation_manuscriptLiteralFourier] at ho
  simp only [inner_zero_right,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] at ho
  have hInt : (∫ ξ : E, G ξ) = C * ∫ ξ : E, F ξ := integral_const_mul C F
  rw [hInt,← mul_assoc] at ho
  have hC : C*C = (↑(((2*Real.pi)^d)⁻¹ : ℝ) : ℂ) := by
    change (a : ℂ)*(a : ℂ) = _
    rw [← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    change (Real.sqrt ((2*Real.pi)^d))⁻¹ * (Real.sqrt ((2*Real.pi)^d))⁻¹ =
      ((2*Real.pi)^d)⁻¹
    rw [← mul_inv,Real.mul_self_sqrt (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _)]
  rw [hC] at ho
  exact ho

end TuranConvex
