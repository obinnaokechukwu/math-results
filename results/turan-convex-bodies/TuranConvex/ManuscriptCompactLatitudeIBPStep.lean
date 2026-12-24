module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TuranConvex.ManuscriptCompactLatitudeLineDerivativeIntegralZero
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring

open Set MeasureTheory
open scoped ContDiff

namespace TuranConvex

/-- The original actual one-step compact complex latitude IBP identity; its compact FTC is the separately checked genuine source helper. -/
public theorem manuscript_compact_latitude_ibp_step
    (φ γ : ℝ → ℝ) (a : ℝ → ℂ) (z : ℂ)
    (hφ : ContDiff ℝ 1 φ) (hγ : ContDiff ℝ 1 γ) (ha : ContDiff ℝ 1 a)
    (haC : HasCompactSupport a)
    (hG : ∀ x ∈ tsupport a, deriv φ x * γ x = 1) :
    z * (∫ x : ℝ, Complex.exp (z*(φ x:ℂ))*a x) =
      -(∫ x : ℝ, Complex.exp (z*(φ x:ℂ)) *
        deriv (fun y : ℝ => (γ y:ℂ)*a y) x) := by
  let b := fun x : ℝ => (γ x:ℂ)*a x
  let e := fun x : ℝ => Complex.exp (z*(φ x:ℂ))
  let F := fun x : ℝ => e x*b x
  have hb : ContDiff ℝ 1 b := (Complex.ofRealCLM.contDiff.comp hγ).mul ha
  have he : ContDiff ℝ 1 e := (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ)).cexp
  have hF : ContDiff ℝ 1 F := he.mul hb
  have hbC : HasCompactSupport b := haC.mul_left
  have hFC : HasCompactSupport F := hbC.mul_left
  have hI₁ : Integrable (fun x => e x*a x) :=
    (he.continuous.mul ha.continuous).integrable_of_hasCompactSupport haC.mul_left
  have hI₂ : Integrable (fun x => e x*deriv b x) :=
    (he.continuous.mul (hb.continuous_deriv le_rfl)).integrable_of_hasCompactSupport hbC.deriv.mul_left
  have hDer (x : ℝ) : deriv F x = e x*deriv b x + z*(e x*a x) := by
    have hReal : HasDerivAt φ (deriv φ x) x := (hφ.differentiable one_ne_zero x).hasDerivAt
    have heD : HasDerivAt e (e x*(z*Complex.ofReal (deriv φ x))) x := by
      change HasDerivAt (fun y : ℝ => Complex.exp (z*Complex.ofReal (φ y)))
        (Complex.exp (z*Complex.ofReal (φ x))*(z*Complex.ofReal (deriv φ x))) x
      exact (hReal.ofReal_comp.const_mul z).cexp
    have hbD : HasDerivAt b (deriv b x) x :=
      (hb.differentiable one_ne_zero x).hasDerivAt
    have hProd : HasDerivAt F
        ((e x*(z*Complex.ofReal (deriv φ x)))*b x + e x*deriv b x) x := heD.mul hbD
    rw [hProd.deriv]
    have hCon : Complex.ofReal (deriv φ x)*b x = a x := by
      by_cases hx : x ∈ tsupport a
      · change Complex.ofReal (deriv φ x)*((γ x : ℂ)*a x) = _
        rw [← mul_assoc,← Complex.ofReal_mul,hG x hx,Complex.ofReal_one,one_mul]
      · have hZ := image_eq_zero_of_notMem_tsupport hx
        simp only [b,hZ,mul_zero]
    calc
      _ = e x*deriv b x + z*(e x*(Complex.ofReal (deriv φ x)*b x)) := by ring
      _ = _ := by rw [hCon]
  have hZero : (∫ x : ℝ, deriv F x) = 0 :=
    manuscript_compact_line_derivative_integral_zero F hF hFC
  have hSum : (∫ x : ℝ, e x*deriv b x) + z*(∫ x : ℝ, e x*a x) = 0 := by
    calc
      _ = ∫ x : ℝ, e x*deriv b x+z*(e x*a x) := by
        rw [integral_add hI₂ (hI₁.const_mul z),integral_const_mul]
      _ = ∫ x : ℝ, deriv F x :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => (hDer x).symm)
      _ = 0 := hZero
  change z*(∫ x : ℝ, e x*a x) = -(∫ x : ℝ, e x*deriv b x)
  exact eq_neg_of_add_eq_zero_right hSum

end TuranConvex
