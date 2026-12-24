module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded
import TuranConvex.CompareShapeVariationLiteralNormalizedApproxIdentity
import Turan.Standalone.PoissonLiteralAtScale
import Turan.Standalone.PoissonLiteralWeightL1AtScale
import Turan.Standalone.PoissonLiteralKernelDataAtScale
import Turan.Standalone.PoissonMonotoneEnergy
import Turan.Standalone.PoissonWeight
import Turan.Standalone.PoissonEuclideanDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Filter MeasureTheory
open scoped Topology

namespace TuranConvex
open TuranLiteralPoisson

public theorem manuscript_actual_nonnegative_Fourier_integrable
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Integrable f)
    (hc : Continuous f) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B)
    (hReal : ∀ ξ, (compareShapeVariation_manuscriptLiteralFourier f ξ).im = 0)
    (hPos : ∀ ξ, 0 ≤ (compareShapeVariation_manuscriptLiteralFourier f ξ).re) :
    Integrable (compareShapeVariation_manuscriptLiteralFourier f) ∧
      (∫ ξ, (compareShapeVariation_manuscriptLiteralFourier f ξ).re) =
        (2*Real.pi)^d*(f 0).re := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let F := compareShapeVariation_manuscriptLiteralFourier f
  let C : ℝ := (2*Real.pi)^d
  let a := poissonScale
  let W (n : ℕ) (ξ : E) := weight (a n) ξ
  let G (ξ : E) := (F ξ).re
  let g (n : ℕ) (ξ : E) := W n ξ * G ξ
  have hFc := (compareShapeVariation_literalFourier_continuous_bounded f hf).1
  have hG : Continuous G := Complex.continuous_re.comp hFc
  have hGB (ξ : E) : ‖G ξ‖ ≤ ∫ x, ‖f x‖ :=
    by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm (F ξ)).trans ((compareShapeVariation_literalFourier_continuous_bounded f hf).2 ξ)
  have hFM (ξ : E) : (G ξ : ℂ) = F ξ := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · exact (Complex.ofReal_im _).trans (hReal ξ).symm
  have hW0 (n : ℕ) (ξ : E) : 0 ≤ W n ξ := (weight_pos_mono_tendsto ξ).1 _
  have hWt (n : ℕ) : Integrable (fun ξ : E => (W n ξ : ℂ)) := manuscript_poisson_test_integrable_at_scale n
  have hgI (n : ℕ) : Integrable (g n) := by
    have hIw := (hWt n).norm.congr (ae_of_all μ fun ξ => by
      change ‖(W n ξ : ℂ)‖ = W n ξ
      rw [Complex.norm_real,Real.norm_of_nonneg (hW0 n ξ)])
    refine (hIw.mul_const (∫ x, ‖f x‖)).mono'
      (hIw.aestronglyMeasurable.mul hG.aestronglyMeasurable) ?_
    exact ae_of_all μ (fun ξ => by
      change ‖W n ξ * G ξ‖ ≤ W n ξ * ∫ x, ‖f x‖
      rw [norm_mul,Real.norm_of_nonneg (hW0 n ξ)]
      exact mul_le_mul_of_nonneg_left (hGB ξ) (hW0 n ξ))
  have hgm (ξ : E) : Monotone (fun n => g n ξ) := by
    intro n m hnm
    exact mul_le_mul_of_nonneg_right ((weight_pos_mono_tendsto ξ).2.1 hnm) (hPos ξ)
  have hgl (ξ : E) : Tendsto (fun n => g n ξ) atTop (𝓝 (G ξ)) := by
    simpa only [g,W,a,one_mul] using ((weight_pos_mono_tendsto ξ).2.2).mul_const (G ξ)
  obtain ⟨hD,hDn,hDmass,_⟩ := @manuscript_poisson_kernel_data_at_scale d
  let J (n : ℕ) : ℂ := ∫ x, (((a n)^d)⁻¹ * unitDensity ((a n)⁻¹ • x)) • f x
  have hJ : Tendsto J atTop (𝓝 (f 0)) :=
    compareShapeVariation_literalKernel_approxIdentity unitDensity hD hDn hDmass
      f hc.stronglyMeasurable hc.continuousAt B hB a poissonScale_pos_tendsto.1 poissonScale_pos_tendsto.2
  have hEq (n : ℕ) : ((∫ ξ, g n ξ : ℝ) : ℂ) = (C : ℂ)*J n := by
    rw [← integral_complex_ofReal]
    have hI : (fun ξ => (g n ξ : ℂ)) = fun ξ : E => (W n ξ : ℂ)*F ξ := by
      funext ξ
      change ((W n ξ * G ξ : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul,hFM ξ]
    rw [hI,compareShapeVariation_manuscriptLiteralFourier_l1_pairing f (fun ξ : E => (W n ξ : ℂ))
      hf (hWt n)]
    change (∫ x : E, compareShapeVariation_manuscriptLiteralFourier (fun ξ : E => (W n ξ : ℂ)) x * f x) =
      (C : ℂ) * (∫ x : E, (((a n)^d)⁻¹ * unitDensity ((a n)⁻¹ • x)) • f x)
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all μ fun x => by
      change compareShapeVariation_manuscriptLiteralFourier
        (fun ξ : E => (weight (poissonScale n) ξ : ℂ)) x * f x =
        (C : ℂ)*(((a n)^d)⁻¹*unitDensity ((a n)⁻¹ • x)) • f x
      rw [manuscript_poisson_test_forward_at_scale n x,Complex.ofReal_mul]
      rw [Complex.real_smul,mul_assoc]
  have hT : Tendsto (fun n => ∫ ξ, g n ξ) atTop (𝓝 (C*(f 0).re)) := by
    have H := (Complex.continuous_re.tendsto _).comp (hJ.const_mul (C : ℂ))
    change Tendsto (fun n => ((C : ℂ)*J n).re) atTop (𝓝 (((C : ℂ)*f 0).re)) at H
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H
    refine H.congr fun n => ?_
    rw [← hEq n,Complex.ofReal_re]
  obtain ⟨hGi,hGM⟩ := integrable_nonnegative_limit_of_integrals hgI hG.aestronglyMeasurable
    (fun n ξ => mul_nonneg (hW0 n ξ) (hPos ξ)) hPos hgm hgl hT
  have hFX : Integrable F := hGi.ofReal.congr (ae_of_all μ hFM)
  exact ⟨hFX,hGM⟩

end TuranConvex
