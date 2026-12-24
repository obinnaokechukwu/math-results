module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set MeasureTheory
namespace TuranConvex

/-- Genuine radial exponential phase increment on the literal interval.
The phase has unit norm and the actual Fourier exponent is unchanged. -/
public theorem manuscript_actual_radial_phase_unit_and_increment
    (κ r : ℝ) (hr₁ : r≤1) :
    let e := fun x : ℝ => Complex.exp (Complex.I*Complex.ofReal (κ*x))
    ‖e r‖=1 ∧ ‖e r-e 1‖≤|κ| * (1-r) := by
  intro e
  let z := Complex.I*Complex.ofReal κ
  have hE : e=(fun x : ℝ => Complex.exp (z*Complex.ofReal x)) := by
    funext x
    change Complex.exp (Complex.I*Complex.ofReal (κ*x))=
      Complex.exp (Complex.I*Complex.ofReal κ*Complex.ofReal x)
    rw [Complex.ofReal_mul,mul_assoc]
  have hUnit (x : ℝ) : ‖e x‖=1 := by
    change ‖Complex.exp (Complex.I*Complex.ofReal (κ*x))‖=1
    rw [mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I _
  have hNz : ‖z‖=|κ| := by
    change ‖Complex.I*Complex.ofReal κ‖=_
    rw [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul]
  have heC : Continuous e := by
    rw [hE]
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have heD (x : ℝ) : HasDerivAt e (e x*z) x := by
    rw [hE]
    simpa only [id_eq,Complex.ofReal_one,mul_one] using!
      ((hasDerivAt_id x).ofReal_comp.const_mul z).cexp
  have hFTC : (∫ x in r..1, e x*z)=e 1-e r :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => heD x)
      ((heC.mul continuous_const).intervalIntegrable r 1)
  have hExp : ‖e r-e 1‖≤|κ| * (1-r) := by
    rw [norm_sub_rev,← hFTC,intervalIntegral.integral_of_le hr₁]
    calc
      _ ≤ ∫ x in Ioc r 1, ‖e x*z‖ := norm_integral_le_integral_norm _
      _ = ∫ x in Ioc r 1, |κ| := integral_congr_ae
        (Filter.Eventually.of_forall (fun x => by
          change ‖e x*z‖=|κ|
          rw [norm_mul,hUnit,hNz,one_mul]))
      _ = _ := by
        rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_comm]
        change |κ| * (volume (Ioc r 1)).toReal=_
        rw [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hr₁)]
  exact ⟨hUnit r,hExp⟩

end TuranConvex
