module
import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
import TuranConvex.ManuscriptOddLatitudePolynomialPrimitive
import TuranConvex.ManuscriptActualLatitudePowerIntegrability
import TuranConvex.ManuscriptLinearPhaseTwoZeroEndpointIBP
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set MeasureTheory Polynomial
namespace TuranConvex

/-- Exact original p=0 transfer: the odd latitude-density transform
has a factor z, and the resulting transform has ball-slice weight.
This identity avoids division by z, so includes zero frequency. -/
public theorem manuscript_actual_odd_latitude_transfer_inverse_phase
    (m : ℕ) (Q : Polynomial ℝ) :
    let b : ℝ := ((m:ℝ)-1)/2
    ∃ R : Polynomial ℝ, R.natDegree ≤ 2*Q.natDegree ∧ ∀ z : ℂ,
      (∫ y in (-1:ℝ)..1, Complex.exp (z*(y:ℂ))*
        Complex.ofReal (y*(1-y^2)^b*Q.eval (y^2))) =
      z*(∫ y in (-1:ℝ)..1, Complex.exp (z*(y:ℂ))*
        Complex.ofReal ((1-y^2)^(b+1)*R.eval y)) := by
  intro b
  have hb : -1 < b := by
    have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
    dsimp only [b]
    linarith
  obtain ⟨U,hU,hD⟩ := manuscript_odd_latitude_polynomial_primitive b hb Q
  refine ⟨-U,by simpa only [Polynomial.natDegree_neg] using hU,fun z => ?_⟩
  let w := fun y : ℝ => 1-y^2
  let e := fun y : ℝ => Complex.exp (z*(y:ℂ))
  let A := fun y : ℝ => Complex.ofReal ((w y)^(b+1)*U.eval y)
  let B := fun y : ℝ => Complex.ofReal (y*(w y)^b*Q.eval (y^2))
  have hb1 : 0 < b+1 := by linarith
  have hA : Continuous A :=
    Complex.continuous_ofReal.comp ((((Real.continuous_rpow_const hb1.le).comp
      (continuous_const.sub (continuous_id.pow 2)))).mul U.continuous)
  have h1 : A (-1) = 0 := by
    simp only [A,w,show (1-(-1:ℝ)^2)=0 from by norm_num,
      Real.zero_rpow hb1.ne',zero_mul,Complex.ofReal_zero]
  have h2 : A 1 = 0 := by
    simp only [A,w,one_pow,sub_self,Real.zero_rpow hb1.ne',zero_mul,Complex.ofReal_zero]
  have hD' (y : ℝ) (hy : y ∈ Ioo (-1:ℝ) 1) : HasDerivAt A (B y) y :=
    (hD y hy).ofReal_comp
  have he : Continuous e :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hCont : Continuous (fun y : ℝ => e y*Complex.ofReal (y*Q.eval (y^2))) :=
    he.mul (Complex.continuous_ofReal.comp (continuous_id.mul (Q.continuous.comp (continuous_id.pow 2))))
  have hw : IntervalIntegrable (fun y : ℝ => (w y)^b) volume (-1) 1 :=
    manuscript_actual_latitude_power_intervalIntegrable m
  have hi := hw.smul_continuousOn hCont.continuousOn
  have hEq : (fun y : ℝ => (w y)^b • (e y*Complex.ofReal (y*Q.eval (y^2)))) =
      (fun y : ℝ => e y*B y) := by
    funext y
    change (w y)^b • (e y*Complex.ofReal (y*Q.eval (y^2))) =
      e y*Complex.ofReal (y*(w y)^b*Q.eval (y^2))
    rw [Complex.real_smul]
    simp only [Complex.ofReal_mul]
    ring
  rw [hEq] at hi
  have hh := manuscript_linear_phase_two_zero_endpoint_ibp z A B hA.continuousOn h1 h2 hD' hi
  change (∫ y in (-1:ℝ)..1, e y*B y) =
    z*(∫ y in (-1:ℝ)..1, e y*Complex.ofReal ((w y)^(b+1)*(-U).eval y))
  simp only [Polynomial.eval_neg, mul_neg, Complex.ofReal_neg, intervalIntegral.integral_neg]
  change (∫ y in (-1:ℝ)..1, e y*B y) = -(z*(∫ y in (-1:ℝ)..1, e y*A y))
  rw [hh,neg_neg]

end TuranConvex
