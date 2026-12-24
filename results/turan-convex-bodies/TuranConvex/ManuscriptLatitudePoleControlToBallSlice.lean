module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
import TuranConvex.ManuscriptLatitudePolynomialFactorOfTwoPoleBound
import TuranConvex.ManuscriptLatitudeTransferPhasePowers
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set MeasureTheory Polynomial
namespace TuranConvex

/-- The actual p≥1 row after Haar averaging: the uniform double-pole
bound, not a supplied derivative-transfer conclusion, gives one
independent real ball-slice polynomial at every complex frequency. -/
public theorem manuscript_latitude_pole_control_to_ball_slice
    (β : ℝ) (hβ : -1 < β) (k : ℕ) (A : Polynomial ℝ) (C : ℝ)
    (hA : ∀ y ∈ Ioo (-1:ℝ) 1, |A.eval y| ≤ C*(1-y^2)^(k+1)) :
    ∃ R : Polynomial ℝ, R.natDegree≤A.natDegree+2*k ∧ ∀ z : ℂ,
      z^k*(∫ y in (-1:ℝ)..1, Complex.exp (z*(y:ℂ))*
        Complex.ofReal ((1-y^2)^β*A.eval y)) =
        ∫ y in (-1:ℝ)..1, Complex.exp (z*(y:ℂ))*
          Complex.ofReal ((1-y^2)^(β+1)*R.eval y) := by
  by_cases h0 : A = 0
  · refine ⟨0,by simp,fun z => ?_⟩
    simp only [h0,Polynomial.eval_zero,mul_zero,Complex.ofReal_zero,intervalIntegral.integral_zero]
  obtain ⟨Q,hQ⟩ := manuscript_latitude_polynomial_factor_of_two_pole_bound (k+1) A C hA
  have hdeg : Q.natDegree≤A.natDegree := by
    apply Polynomial.natDegree_le_of_dvd _ h0
    exact ⟨(1-Polynomial.X^2)^(k+1),by rw [hQ,mul_comm]⟩
  have hb : 0 < β+1 := by linarith
  obtain ⟨R,hR,hAll⟩ := manuscript_latitude_transfer_phase_powers (β+1) hb k Q
  refine ⟨R,hR.trans (Nat.add_le_add_right hdeg _),fun z => ?_⟩
  have hEq :
      (∫ y in (-1:ℝ)..1, Complex.exp (z*(y:ℂ))*Complex.ofReal ((1-y^2)^β*A.eval y)) =
      ∫ y in (-1:ℝ)..1, Complex.exp (z*(y:ℂ))*
        Complex.ofReal ((1-y^2)^(β+1+(k:ℝ))*Q.eval y) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
      intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_
    have hpos : 0 < 1-y^2 := by
      have H := mul_pos (sub_pos.mpr hy.2) (by linarith only [hy.1] : 0<1+y)
      nlinarith only [H]
    change Complex.exp (z*(y:ℂ))*Complex.ofReal ((1-y^2)^β*A.eval y) =
      Complex.exp (z*(y:ℂ))*Complex.ofReal ((1-y^2)^(β+1+(k:ℝ))*Q.eval y)
    rw [hQ,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,
      Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_X]
    have hPow : (1-y^2)^β*(1-y^2)^(k+1) = (1-y^2)^(β+1+(k:ℝ)) := by
      rw [← Real.rpow_natCast (1-y^2) (k+1),← Real.rpow_add hpos]
      congr 1
      push_cast
      ring
    rw [← mul_assoc ((1-y^2)^β) ((1-y^2)^(k+1)) (Q.eval y),hPow]
  rw [hEq]
  exact hAll z

end TuranConvex
