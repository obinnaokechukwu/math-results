module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-phase determinant inequalities
The two scalar estimates used in the proof of the determinant minorant lemma.
They concern pointwise values only and do not assert Fourier support.
-/
public section
namespace TuranConvex

/-- The squared determinant of the two circle vectors is bounded by twice
the sum of the squared horizontal coordinates. -/
theorem determinant_sine_sq_le (t u : ℝ) :
    (Real.sin (t-u))^2 ≤ 2*((Real.cos t)^2 + (Real.cos u)^2) := by
  have ht : (Real.sin t)^2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t)]
  have hu : (Real.sin u)^2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.cos u)]
  have h₁ := mul_le_mul_of_nonneg_right ht (sq_nonneg (Real.cos u))
  have h₂ := mul_le_mul_of_nonneg_left hu (sq_nonneg (Real.cos t))
  rw [Real.sin_sub]
  nlinarith only [h₁, h₂,
    sq_nonneg (Real.sin t * Real.cos u + Real.cos t * Real.sin u)]

/-- Two chosen diagonal terms pay for the weighted determinant, at all
real phases, without an assumption on the signs of the coefficients. -/
theorem weighted_determinant_le (a b t u : ℝ) :
    (min (a^2) (b^2) / 2) * (Real.sin (t-u))^2 ≤
      a^2*(Real.cos t)^2 + b^2*(Real.cos u)^2 := by
  have hm : 0 ≤ min (a^2) (b^2) := le_min (sq_nonneg _) (sq_nonneg _)
  have hw := mul_le_mul_of_nonneg_left (determinant_sine_sq_le t u) hm
  have ha := mul_le_mul_of_nonneg_right (min_le_left (a^2) (b^2))
    (sq_nonneg (Real.cos t))
  have hb := mul_le_mul_of_nonneg_right (min_le_right (a^2) (b^2))
    (sq_nonneg (Real.cos u))
  nlinarith only [hw, ha, hb]

end TuranConvex
