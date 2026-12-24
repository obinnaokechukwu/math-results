module
public import TuranConvex.ManuscriptResidualSpectralPlateau
public import TuranConvex.ManuscriptScalarL1ConvolutionAndFourier
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_residual_spectral_plateau_literal_fourier_product (t : ℝ) :
    manuscript_scalar_negative_fourier (fun s => (manuscript_residual_spectral_plateau s : ℂ)) t =
      (2 : ℂ)⁻¹ *
        ((∫ x in Icc (-3 : ℝ) 3, Complex.exp ((-(x*t) : ℝ) * Complex.I)) *
         (∫ y in Icc (-1 : ℝ) 1, Complex.exp ((-(y*t) : ℝ) * Complex.I))) := by
  let I (r : ℝ) := (Icc (-r) r).indicator (fun _ : ℝ => (1 : ℂ))
  have hI (r : ℝ) : Integrable (I r) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  let A := manuscript_scalar_L1_convolution (I 3) (I 1)
  have hp (s : ℝ) : (manuscript_residual_spectral_plateau s : ℂ) = (2 : ℂ)⁻¹ * A s := by
    rw [manuscript_residual_spectral_plateau_exact_overlap]
    rw [Complex.ofReal_mul, Complex.ofReal_inv,
      show ((2 : ℝ) : ℂ) = (2 : ℂ) from by norm_num]
    congr 1
    let B (y : ℝ) : ℝ := (Icc (-3 : ℝ) 3).indicator (fun _ => (1 : ℝ)) (s-y)
    change (↑(∫ y in Icc (-1 : ℝ) 1, B y) : ℂ) = ∫ y : ℝ, I 3 (s-y) * I 1 y
    have hCast : (↑(∫ y in Icc (-1 : ℝ) 1, B y) : ℂ) =
          ∫ y in Icc (-1 : ℝ) 1, (B y : ℂ) :=
      (integral_complex_ofReal (μ := (volume : Measure ℝ).restrict (Icc (-1) 1)) (f := B)).symm
    have hLift (y : ℝ) : (B y : ℂ) = I 3 (s-y) := by
      by_cases h : s-y ∈ Icc (-3 : ℝ) 3
      · have hB : B y = 1 := indicator_of_mem h _
        have hI₃ : I 3 (s-y) = 1 := indicator_of_mem h _
        rw [hB,hI₃,Complex.ofReal_one]
      · have hB : B y = 0 := indicator_of_notMem h _
        have hI₃ : I 3 (s-y) = 0 := indicator_of_notMem h _
        rw [hB,hI₃,Complex.ofReal_zero]
    rw [hCast]
    simp_rw [hLift]
    have heq : (fun y : ℝ => I 3 (s-y) * I 1 y) =
        (Icc (-1 : ℝ) 1).indicator (fun y : ℝ => I 3 (s-y)) := by
      funext y
      by_cases h1 : y ∈ Icc (-1 : ℝ) 1
      · have h1' : I 1 y = 1 := indicator_of_mem h1 _
        rw [h1',mul_one,indicator_of_mem h1]
      · have h1' : I 1 y = 0 := indicator_of_notMem h1 _
        rw [h1',mul_zero,indicator_of_notMem h1]
    rw [heq, integral_indicator measurableSet_Icc]
  let P (x : ℝ) := Complex.exp ((-(x*t) : ℝ) * Complex.I)
  have hF (r : ℝ) : manuscript_scalar_negative_fourier (I r) t = ∫ x in Icc (-r) r, P x := by
    change (∫ x : ℝ, I r x * P x) = _
    have heq : (fun x : ℝ => I r x * P x) = (Icc (-r) r).indicator P := by
      funext x
      by_cases hx : x ∈ Icc (-r) r
      · simp only [I, indicator_of_mem hx, one_mul]
      · simp only [I, indicator_of_notMem hx, zero_mul]
    rw [heq, integral_indicator measurableSet_Icc]
  change (∫ x : ℝ, (manuscript_residual_spectral_plateau x : ℂ) * P x) = _
  have H (x : ℝ) : (manuscript_residual_spectral_plateau x : ℂ) * P x =
      (2 : ℂ)⁻¹ * (A x * P x) := by rw [hp, mul_assoc]
  simp_rw [H]
  rw [integral_const_mul]
  have hA : (∫ x : ℝ, A x * P x) =
      manuscript_scalar_negative_fourier (I 3) t * manuscript_scalar_negative_fourier (I 1) t :=
    (manuscript_scalar_L1_convolution_literal_fourier (I 3) (I 1) (hI 3) (hI 1)).2 t
  rw [hA, hF 3, hF 1]

end TuranConvex
