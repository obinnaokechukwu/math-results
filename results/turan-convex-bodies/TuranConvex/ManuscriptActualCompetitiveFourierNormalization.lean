module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Metric
open scoped Pointwise

namespace TuranConvex

public theorem manuscript_actual_competitive_fourier_normalization
    {d : ℕ} (f : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (hf : Continuous f) (hComp : HasCompactSupport f) (hf0 : f 0 = 1)
    (hI : 0 < ∫ x, f x)
    (hL1 : Integrable (compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ))))
    (hReal : ∀ ξ, (compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ)) ξ).im = 0)
    (hPos : ∀ ξ, 0 ≤ (compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ)) ξ).re)
    (hEven : Function.Even (compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ)))) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let I := ∫ x, f x
    let fN := fun x : E => ((I⁻¹ : ℝ) : ℂ)*(f x : ℂ)
    let F := compareShapeVariation_manuscriptLiteralFourier fN
    Continuous fN ∧ HasCompactSupport fN ∧ MemLp fN 2 μ ∧
    Function.support fN ⊆ Function.support f ∧ (fN 0).re = I⁻¹ ∧
    Integrable F μ ∧ F 0 = 1 ∧ (∀ ξ, (F ξ).im = 0) ∧ (∀ ξ, 0 ≤ (F ξ).re) ∧ Function.Even F ∧
    (fun x : E => (I : ℂ)*fN x) = fun x => (f x : ℂ) := by
  intro E μ I fN F
  have hIc : (I : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hI.ne'
  have hFN : F = fun ξ : E => ((I⁻¹ : ℝ) : ℂ)*
      compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ)) ξ := by
    funext ξ
    let k := fun x : E => Complex.exp ((↑(-inner ℝ x ξ) : ℂ)*Complex.I)
    change (∫ x : E, k x*(((I⁻¹ : ℝ) : ℂ)*(f x : ℂ))) =
      ((I⁻¹ : ℝ) : ℂ)*(∫ x : E, k x * (f x : ℂ))
    calc
      _ = ∫ x : E, ((I⁻¹ : ℝ) : ℂ)*(k x*(f x : ℂ)) :=
        integral_congr_ae (ae_of_all μ (fun x => mul_left_comm (k x) _ _))
      _ = _ := integral_const_mul _ _
  have hC : Continuous fN := continuous_const.mul (Complex.continuous_ofReal.comp hf)
  have hS : Function.support fN ⊆ Function.support f := by
    intro x hx
    apply Function.mem_support.mpr
    intro h
    apply Function.mem_support.mp hx
    change ((I⁻¹ : ℝ) : ℂ)*(f x : ℂ)=0
    rw [h,Complex.ofReal_zero,mul_zero]
  have hCo : HasCompactSupport fN :=
    hComp.of_isClosed_subset isClosed_closure (closure_mono hS)
  have hTwo : MemLp fN 2 μ := hC.memLp_of_hasCompactSupport hCo
  have hO : (fN 0).re = I⁻¹ := by
    change (((I⁻¹ : ℝ) : ℂ)*(f 0 : ℂ)).re = _
    rw [hf0,Complex.ofReal_one,mul_one,Complex.ofReal_re]
  have hOrig0 : compareShapeVariation_manuscriptLiteralFourier (fun x : E => (f x : ℂ)) 0 =
      (I : ℂ) := by
    change ∫ x : E, Complex.exp ((↑(-inner ℝ x 0) : ℂ)*Complex.I)*(f x : ℂ) = (I : ℂ)
    simp only [inner_zero_right,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
    exact integral_complex_ofReal
  refine ⟨hC,hCo,hTwo,hS,hO,?_,?_,?_,?_,?_,?_⟩
  · rw [hFN]
    exact hL1.const_mul _
  · rw [hFN]
    change ((I⁻¹ : ℝ) : ℂ)*compareShapeVariation_manuscriptLiteralFourier (fun x : E => (f x : ℂ)) 0 = 1
    rw [hOrig0,Complex.ofReal_inv,inv_mul_cancel₀ hIc]
  · rw [hFN]
    intro ξ
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hReal,zero_mul,mul_zero,add_zero]
  · rw [hFN]
    intro ξ
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hI.le) (hPos ξ)
  · rw [hFN]
    intro ξ
    exact congrArg (fun z : ℂ => ((I⁻¹ : ℝ) : ℂ)*z) (hEven ξ)
  · funext x
    change (I : ℂ)*(((I⁻¹ : ℝ) : ℂ)*(f x : ℂ)) = _
    rw [← mul_assoc,Complex.ofReal_inv,mul_inv_cancel₀ hIc,one_mul]

end TuranConvex
