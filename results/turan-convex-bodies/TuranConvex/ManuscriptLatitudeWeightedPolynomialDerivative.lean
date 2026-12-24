module
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set

namespace TuranConvex

@[expose] public noncomputable def manuscript_latitude_weighted_polynomial_step
    (a : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  (1-Polynomial.X^2)*P.derivative - Polynomial.C (2*a)*Polynomial.X*P

/-- Exact weighted derivative in L13 Claim 3. Each transferred derivative
lowers the latitude exponent by one, preserving a literal polynomial. -/
public theorem manuscript_latitude_weighted_polynomial_hasDerivAt
    (a : ℝ) (P : Polynomial ℝ) (y : ℝ) (hy : y ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun x : ℝ => (1-x^2)^a * P.eval x)
      ((1-y^2)^(a-1)*(manuscript_latitude_weighted_polynomial_step a P).eval y) y := by
  have w0 : 0 < 1-y^2 := by
    have h := mul_pos (sub_pos.mpr hy.2) (by linarith only [hy.1] : 0 < 1+y)
    nlinarith only [h]
  have hw : HasDerivAt (fun x : ℝ => 1-x^2) (-2*y) y := by
    have H := ((hasDerivAt_id y).pow 2).const_sub (1:ℝ)
    convert H using 1
    · funext z
      rfl
    · simp only [id_eq]
      norm_num
  have hP := (hw.rpow_const (p := a) (Or.inl w0.ne')).mul (P.hasDerivAt y)
  convert hP using 1
  have hpow : (1-y^2)^a = (1-y^2)^(a-1)*(1-y^2) := by
    calc
      _ = (1-y^2)^((a-1)+1) := congrArg (fun r : ℝ => (1-y^2)^r) (by ring)
      _ = _ := by rw [Real.rpow_add w0,Real.rpow_one]
  simp only [manuscript_latitude_weighted_polynomial_step,Polynomial.eval_sub,
    Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
  rw [hpow]
  ring

end TuranConvex
