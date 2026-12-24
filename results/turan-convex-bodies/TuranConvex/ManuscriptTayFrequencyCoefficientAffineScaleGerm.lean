module

public import TuranConvex.ManuscriptExpParamCoeffCongrGerm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

namespace TuranConvex

/-- Exact scaling of the actual frequency coefficient recurrence.
Each power of frequency comes from one differentiated phase;
the amplitude scale enters only once. Works even when λ=0. -/
public theorem manuscript_tay_frequency_coeff_affine_scale
    (b : ℝ → ℝ) (a : ℝ → ℂ) (y lam : ℝ) (ν : ℂ) :
    ∀ j p s, manuscriptExpParamCoeff (fun u => y+lam*b u)
      (fun u => ν*a u) j p s =
      (Complex.ofReal lam)^p*ν*manuscriptExpParamCoeff b a j p s := by
  intro j
  induction j with
  | zero =>
    intro p s
    cases p <;> simp [manuscriptExpParamCoeff]
  | succ j ih =>
    intro p s
    let c := manuscriptExpParamCoeff b a j
    let C := manuscriptExpParamCoeff (fun u => y+lam*b u) (fun u => ν*a u) j
    have hFun (p : ℕ) : C p=(fun u => ((Complex.ofReal lam)^p*ν)*c p u) :=
      funext (ih p)
    have hD (p : ℕ) : deriv (C p) s=((Complex.ofReal lam)^p*ν)*deriv (c p) s := by
      rw [hFun,deriv_const_mul_field]
    have hB : deriv (fun u => y+lam*b u) s=lam*deriv b s := by
      rw [deriv_const_add,deriv_const_mul_field]
    cases p with
    | zero =>
      change deriv (C 0) s+0=(Complex.ofReal lam)^0*ν*(deriv (c 0) s+0)
      simp only [hD,add_zero]
    | succ p =>
      change deriv (C (p+1)) s+
        Complex.ofReal (deriv (fun u => y+lam*b u) s)*C p s =
        (Complex.ofReal lam)^(p+1)*ν*
          (deriv (c (p+1)) s+Complex.ofReal (deriv b s)*c p s)
      rw [hD,hB,Complex.ofReal_mul,show C p s=
        (Complex.ofReal lam)^p*ν*c p s from ih p s,pow_succ]
      ring

/-- The local identity is enough for the actual oscillatory
derivative at zero; there is no global equality assumption
for the smooth pole quotient or amplitude. -/
public theorem manuscript_tay_frequency_coeff_affine_scale_germ
    (b B : ℝ → ℝ) (a A : ℝ → ℂ) (y lam : ℝ) (ν : ℂ)
    (hb : b =ᶠ[𝓝 (0:ℝ)] (fun u => y+lam*B u))
    (ha : a =ᶠ[𝓝 (0:ℝ)] (fun u => ν*A u)) :
    ∀ j p, manuscriptExpParamCoeff b a j p 0 =
      (Complex.ofReal lam)^p*ν*manuscriptExpParamCoeff B A j p 0 := by
  intro j p
  exact ((manuscript_exp_param_coeff_congr_germ hb ha j p).eq_of_nhds).trans
    (manuscript_tay_frequency_coeff_affine_scale B A y lam ν j p 0)

end TuranConvex
