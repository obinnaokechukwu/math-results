module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

public section

open MeasureTheory

namespace TuranConvex

/-- Exact finite integral of the physical Cauchy profile. This is an
independent actual Poisson-kernel route to the Fourier energy identity,
not a claim about the Gaussian kernel. -/
theorem compareShapeVariation_oneDimensionalCauchyMass_finite
    (a : ℝ) (R : ℝ) :
    (∫ x in -R..R, (a/(a^2+x^2))/Real.pi) =
      (Real.arctan (R/a)-Real.arctan ((-R)/a))/Real.pi := by
  rw [intervalIntegral.integral_div, integral_div_sq_add_sq]

/-- Exact physical negative-phase damped Fourier integral on the positive
half of a finite interval. No Fourier/inversion theorem is used. -/
theorem compareShapeVariation_oneDimensionalPoissonTransform_finite
    (a : ℝ) (ha : 0 < a) (w R : ℝ) :
    let c : ℂ := (a : ℂ) + (w : ℂ) * Complex.I
    (∫ x in 0..R, (Real.exp (-a*x) : ℂ) *
      Complex.exp (↑(-w*x) * Complex.I)) =
      (1 - Complex.exp (-c * (R : ℂ))) / c := by
  intro c
  have hcre : c.re = a := by simp [c, Complex.add_re, Complex.mul_re]
  have hcn : c ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    rw [hcre, Complex.zero_re] at hh
    exact ha.ne' hh
  have hInt (x : ℝ) :
      (Real.exp (-a*x) : ℂ) * Complex.exp (↑(-w*x) * Complex.I) =
        Complex.exp (-c * (x : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [c, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  calc
    (∫ x in 0..R, (Real.exp (-a*x) : ℂ) *
        Complex.exp (↑(-w*x) * Complex.I)) =
      ∫ x in 0..R, Complex.exp (-c * (x : ℂ)) := by
        simp only [hInt]
    _ = (Complex.exp (-c * (R : ℂ)) -
        Complex.exp (-c * (0 : ℂ))) / (-c) :=
      integral_exp_mul_complex (neg_ne_zero.mpr hcn)
    _ = _ := by rw [mul_zero, Complex.exp_zero, div_neg, ← neg_div, neg_sub]

end TuranConvex
