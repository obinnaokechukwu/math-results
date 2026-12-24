module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set MeasureTheory

namespace TuranConvex

/-- The axial even projection of one genuine weighted Fourier integral.
A(z) includes already the real latitude power; the identity remains
valid at zero frequency and preserves the same exact support. -/
public theorem manuscript_latitude_linear_phase_even_projection
    (z : ℂ) (A : ℝ → ℂ)
    (hA : IntervalIntegrable (fun x : ℝ => Complex.exp (z*(x:ℂ))*A x) volume (-1) 1)
    (hB : IntervalIntegrable (fun x : ℝ => Complex.exp (z*(x:ℂ))*A (-x)) volume (-1) 1) :
    (∫ x in (-1:ℝ)..1, Complex.exp (z*(x:ℂ))*((A x+A (-x))/2)) =
      ((∫ x in (-1:ℝ)..1, Complex.exp (z*(x:ℂ))*A x) +
        (∫ x in (-1:ℝ)..1, Complex.exp ((-z)*(x:ℂ))*A x))/2 := by
  have href :
      (∫ x in (-1:ℝ)..1, Complex.exp (z*(x:ℂ))*A (-x)) =
        ∫ x in (-1:ℝ)..1, Complex.exp ((-z)*(x:ℂ))*A x := by
    have h := intervalIntegral.integral_comp_neg
      (a := (-1:ℝ)) (b := 1) (f := fun x : ℝ => Complex.exp ((-z)*(x:ℂ))*A x)
    simpa only [neg_neg, Complex.ofReal_neg, mul_neg, neg_mul] using h
  have h1 :
      (fun x : ℝ => Complex.exp (z*(x:ℂ))*((A x+A (-x))/2)) =
      (fun x : ℝ => (2:ℂ)⁻¹*(Complex.exp (z*(x:ℂ))*A x +
        Complex.exp (z*(x:ℂ))*A (-x))) := by
    funext x
    ring
  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hA hB, href]
  ring

end TuranConvex
