module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.ManuscriptRadialPolynomialHilbertCoordinates
public import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Metric Set
open scoped BigOperators

namespace TuranConvex

/-- The actual physical polynomial coefficients after subtracting the unit-ball
indicator, the representative of the manuscript's distinguished profile φ. -/
@[expose] public def manuscriptProfileDeltaCoefficients {r : ℕ}
    (q : Fin (r+1) → ℝ) (j : Fin (r+1)) : ℝ :=
  q j - if j = 0 then 1 else 0

public theorem manuscript_ball_polynomial_density_sub_unit_ball
    (d r : ℕ) (q : Fin (r+1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    manuscriptBallPolynomialDensity d r (manuscriptProfileDeltaCoefficients q) x =
      manuscriptBallPolynomialDensity d r q x -
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ => (1 : ℂ)) x := by
  let B := closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  have hConstant :
      (∑ j : Fin (r+1), (if j = 0 then (1 : ℝ) else 0) * ‖x‖^(2*j.val)) = 1 := by
    classical
    rw [Finset.sum_eq_single (0 : Fin (r+1))]
    · simp
    · intro j _ hj
      simp only [ite_eq_right hj, zero_mul]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hPoly :
      manuscriptBallPolynomial (manuscriptProfileDeltaCoefficients q) x =
        manuscriptBallPolynomial q x - 1 := by
    simp only [manuscriptBallPolynomial, manuscriptProfileDeltaCoefficients,
      sub_mul, Finset.sum_sub_distrib, hConstant]
  change B.indicator _ x = B.indicator _ x - B.indicator _ x
  by_cases hx : x ∈ B
  · simp only [indicator_of_mem hx, hPoly, Complex.ofReal_sub, Complex.ofReal_one]
  · simp only [indicator_of_notMem hx, sub_zero]

public theorem manuscript_ball_polynomial_density_norm_sq_eq_restricted
    {d r : ℕ} (a : EuclideanSpace ℝ (Fin (r+1))) :
    (∫ x, ‖manuscriptBallPolynomialDensity (d+1) r a.ofLp x‖^2) =
    ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      (manuscriptRadialPolynomial a x)^2 := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let B := closedBall (0 : E) 1
  change (∫ x, ‖manuscriptBallPolynomialDensity (d+1) r a.ofLp x‖^2) =
    ∫ x in B, (manuscriptRadialPolynomial a x)^2
  rw [← integral_indicator (measurableSet_closedBall : MeasurableSet B)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have hPoly : manuscriptBallPolynomial a.ofLp x = manuscriptRadialPolynomial a x := by
    simp only [manuscriptBallPolynomial, manuscriptRadialPolynomial, pow_mul]
  change ‖B.indicator (fun y => Complex.ofReal (manuscriptBallPolynomial a.ofLp y)) x‖^2 =
    B.indicator (fun y => (manuscriptRadialPolynomial a y)^2) x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx, indicator_of_mem hx, hPoly, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  · simp only [indicator_of_notMem hx, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

end TuranConvex
