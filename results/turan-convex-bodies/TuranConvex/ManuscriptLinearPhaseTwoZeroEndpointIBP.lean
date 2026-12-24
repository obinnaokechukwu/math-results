module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Set MeasureTheory

namespace TuranConvex

/-- Endpoint-valid linear phase IBP, also valid when z=0: the derivative
need only exist on the open latitude interval and be interval integrable. -/
public theorem manuscript_linear_phase_two_zero_endpoint_ibp
    (z : ℂ) (A B : ℝ → ℂ)
    (hA : ContinuousOn A (Icc (-1:ℝ) 1)) (hLeft : A (-1) = 0) (hRight : A 1 = 0)
    (hD : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt A (B x) x)
    (hB : IntervalIntegrable (fun x : ℝ => Complex.exp (z*(x:ℂ))*B x) volume (-1) 1) :
    z*(∫ x in (-1:ℝ)..1, Complex.exp (z*(x:ℂ))*A x) =
      -(∫ x in (-1:ℝ)..1, Complex.exp (z*(x:ℂ))*B x) := by
  let e := fun x : ℝ => Complex.exp (z*(x:ℂ))
  have he : Continuous e :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hEA : IntervalIntegrable (fun x => e x*A x) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact he.continuousOn.mul hA
  have hEB : IntervalIntegrable (fun x => e x*B x) volume (-1) 1 := hB
  have hZ : IntervalIntegrable (fun x => z*(e x*A x)) volume (-1) 1 := hEA.const_mul z
  have hd (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
      HasDerivAt (fun x => e x*A x) (z*(e x*A x)+e x*B x) x := by
    have he' : HasDerivAt e (e x*z) x := by
      simpa only [e, id_eq, Complex.ofReal_one, mul_one] using
        (((hasDerivAt_id x).ofReal_comp.const_mul z).cexp)
    convert he'.mul (hD x hx) using 1
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1:ℝ) ≤ 1) (he.continuousOn.mul hA) hd (hZ.add hEB)
  change (∫ x in (-1:ℝ)..1, z*(e x*A x)+e x*B x) = e 1*A 1-e (-1)*A (-1) at hi
  rw [intervalIntegral.integral_add hZ hEB,intervalIntegral.integral_const_mul,
    hRight,hLeft,mul_zero,mul_zero,sub_self] at hi
  exact eq_neg_of_add_eq_zero_left hi

end TuranConvex
