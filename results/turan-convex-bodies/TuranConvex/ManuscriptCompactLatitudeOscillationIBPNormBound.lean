module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptCompactLatitudeOscillationIBPIterate
import Mathlib.Analysis.Complex.Trigonometric

open MeasureTheory
open scoped ContDiff

namespace TuranConvex

/-- Exact quantitative step for the literal scalar annular IBP.
The right-hand side is the L¹ norm of the actual iterated adjoint
amplitude, not an assumed oscillatory constant. -/
public theorem manuscript_compact_latitude_oscillation_ibp_norm_bound
    (φ γ : ℝ → ℝ) (a : ℝ → ℂ) (ν : ℝ)
    (hφ : ContDiff ℝ 1 φ) (hγ : ∀ n : ℕ, ContDiff ℝ n γ)
    (ha : ∀ n : ℕ, ContDiff ℝ n a) (haC : HasCompactSupport a)
    (hG : ∀ x ∈ tsupport a, deriv φ x*γ x=1) :
    let z := Complex.I*Complex.ofReal ν
    let F : ℕ → ℝ → ℂ := Nat.rec a
      (fun _ f => deriv (fun x : ℝ => Complex.ofReal (γ x)*f x))
    ∀ j : ℕ,
      |ν|^j * ‖∫ x : ℝ, Complex.exp (z*Complex.ofReal (φ x))*a x‖ ≤
        ∫ x : ℝ, ‖F j x‖ := by
  intro z F j
  let e := fun x : ℝ => Complex.exp (z*Complex.ofReal (φ x))
  let I := ∫ x : ℝ, e x*a x
  have he (x : ℝ) : ‖e x‖=1 := by
    change ‖Complex.exp ((Complex.I*Complex.ofReal ν)*Complex.ofReal (φ x))‖=1
    rw [mul_assoc,← Complex.ofReal_mul,mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I _
  have hz : ‖z‖=|ν| := by
    change ‖Complex.I*Complex.ofReal ν‖=_
    rw [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul]
  have hE : z^j*I=(-1:ℂ)^j*(∫ x : ℝ, e x*F j x) :=
    (manuscript_compact_latitude_oscillation_ibp_iterate φ γ a ν hφ hγ ha haC hG j).2
  have hN := congrArg norm hE
  rw [norm_mul,norm_pow,hz,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at hN
  change |ν|^j * ‖I‖ ≤ _
  rw [hN]
  calc
    _ ≤ ∫ x : ℝ, ‖e x*F j x‖ := norm_integral_le_integral_norm _
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x => by
      change ‖e x * F j x‖ = ‖F j x‖
      rw [norm_mul,he x,one_mul])

end TuranConvex
