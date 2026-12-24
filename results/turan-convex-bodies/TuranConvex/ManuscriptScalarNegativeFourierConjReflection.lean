module
public import TuranConvex.ManuscriptScalarL1ConvolutionAndFourier
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TuranConvex.ManuscriptBoasKacLineReflectionHaar
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_scalar_negative_fourier_conj_reflection (g : ℝ → ℂ) (t : ℝ) :
    manuscript_scalar_negative_fourier (fun x => conj (g (-x))) t =
      conj (manuscript_scalar_negative_fourier g t) := by
  let E (x : ℝ) := Complex.exp ((-(x*t) : ℝ) * Complex.I)
  have hE (x : ℝ) : conj (E (-x)) = E x := by
    unfold E
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, neg_mul, neg_neg, mul_neg]
  let H := fun x : ℝ => conj (g x * E x)
  have hReflect : (∫ x : ℝ, H (-x)) = ∫ x : ℝ, H x :=
    manuscript_boas_kac_line_reflection_haar.integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding H
  calc
    manuscript_scalar_negative_fourier (fun x => conj (g (-x))) t =
        (∫ x : ℝ, H (-x)) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change conj (g (-x)) * E x = conj (g (-x) * E (-x))
      rw [map_mul,hE]
    _ = (∫ x : ℝ, H x) := hReflect
    _ = conj (manuscript_scalar_negative_fourier g t) := integral_conj

end TuranConvex
