module
import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
import TuranConvex.ManuscriptLatitudeWeightedPolynomialDerivative
import TuranConvex.ManuscriptLinearPhaseTwoZeroEndpointIBP
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set MeasureTheory Polynomial
namespace TuranConvex

/-- All p−1 derivatives are transferred off the phase onto the
weight and polynomial, retaining the exact original slice exponent.
The polynomial is chosen before z; its degree bound is uniform. -/
public theorem manuscript_latitude_transfer_phase_powers
    (b : ℝ) (hb : 0 < b) (n : ℕ) (P : Polynomial ℝ) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ P.natDegree+2*n ∧ ∀ z : ℂ,
      z^n*(∫ x in (-1:ℝ)..1, Complex.exp (z*(x:ℂ))*
        Complex.ofReal ((1-x^2)^(b+(n:ℝ))*P.eval x)) =
      ∫ x in (-1:ℝ)..1, Complex.exp (z*(x:ℂ))*
        Complex.ofReal ((1-x^2)^b*Q.eval x) := by
  induction n generalizing P with
  | zero =>
    refine ⟨P,by simp,fun z => ?_⟩
    simp only [pow_zero,one_mul,Nat.cast_zero,add_zero]
  | succ k ih =>
    let a : ℝ := b+(k:ℝ)+1
    let R := manuscript_latitude_weighted_polynomial_step a P
    let V := -R
    have hR : R.natDegree ≤ P.natDegree+2 := by
      have h0 : ((1:Polynomial ℝ)-X^2).natDegree ≤ 2 :=
        (Polynomial.natDegree_sub_le _ _).trans (by rw [Polynomial.natDegree_one,Polynomial.natDegree_X_pow]; omega)
      have ha1 := Polynomial.natDegree_mul_le_of_le h0 (Polynomial.natDegree_derivative_le P)
      have ha2 := Polynomial.natDegree_C_mul_le (2*a) (X*P)
      have ha3 := Polynomial.natDegree_mul_le (p := (X:Polynomial ℝ)) (q := P)
      rw [Polynomial.natDegree_X] at ha3
      have he : (Polynomial.C (2*a)*X*P).natDegree ≤ P.natDegree+2 := by
        rw [mul_assoc]
        omega
      change ((1-X^2)*P.derivative - Polynomial.C (2*a)*X*P).natDegree ≤ _
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) he)
    obtain ⟨Q,hQ,hIH⟩ := ih V
    refine ⟨Q,?_,fun z => ?_⟩
    · dsimp only [V] at hQ
      rw [Polynomial.natDegree_neg] at hQ
      omega
    let w := fun x : ℝ => (1-x^2)
    let A := fun x : ℝ => Complex.ofReal ((w x)^a*P.eval x)
    let B := fun x : ℝ => Complex.ofReal ((w x)^(a-1)*R.eval x)
    have ha0 : 0 < a-1 := by
      have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
      dsimp only [a]
      linarith
    have ha : 0 < a := by linarith
    have hw : Continuous w := continuous_const.sub (continuous_id.pow 2)
    have hA : Continuous A :=
      Complex.continuous_ofReal.comp (((Real.continuous_rpow_const ha.le).comp hw).mul P.continuous)
    have hB : Continuous B :=
      Complex.continuous_ofReal.comp (((Real.continuous_rpow_const ha0.le).comp hw).mul R.continuous)
    have hLeft : A (-1) = 0 := by
      simp only [A,w,show (1-(-1:ℝ)^2)=0 from by norm_num,Real.zero_rpow ha.ne',zero_mul,Complex.ofReal_zero]
    have hRight : A 1 = 0 := by
      simp only [A,w,one_pow,sub_self,Real.zero_rpow ha.ne',zero_mul,Complex.ofReal_zero]
    have hD (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) : HasDerivAt A (B x) x :=
      (manuscript_latitude_weighted_polynomial_hasDerivAt a P x hx).ofReal_comp
    have hzB : IntervalIntegrable (fun x : ℝ => Complex.exp (z*(x:ℂ))*B x) volume (-1) 1 :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hB).intervalIntegrable _ _
    have h := manuscript_linear_phase_two_zero_endpoint_ibp z A B hA.continuousOn hLeft hRight hD hzB
    have haS : b+((k+1:ℕ):ℝ)=a := by push_cast; ring
    have haK : a-1=b+(k:ℝ) := by dsimp only [a]; ring
    rw [haS,pow_succ,mul_assoc]
    change z^k*(z*(∫ x in (-1:ℝ)..1, Complex.exp (z*(x:ℂ))*A x)) = _
    rw [h,←intervalIntegral.integral_neg]
    have he (x : ℝ) : -(Complex.exp (z*(x:ℂ))*B x) =
        Complex.exp (z*(x:ℂ))*Complex.ofReal ((1-x^2)^(b+(k:ℝ))*V.eval x) := by
      rw [show B x = Complex.ofReal ((1-x^2)^(a-1)*R.eval x) from rfl,haK]
      simp only [V,Polynomial.eval_neg,mul_neg,Complex.ofReal_neg]
    simp_rw [he]
    exact hIH z

end TuranConvex
