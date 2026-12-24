module
public import TuranConvex.ManuscriptExponentialParameterDerivativeFrequencyPolynomial
import Mathlib.Analysis.Calculus.Deriv.Basic

open Filter
open scoped Topology
namespace TuranConvex

/-- Exact exponential frequency coefficients depend only on the
local phase and amplitude germs at the differentiated parameter. -/
public theorem manuscript_exp_param_coeff_congr_germ {s : ℝ}
    {b B : ℝ → ℝ} {a A : ℝ → ℂ}
    (hb : b=ᶠ[𝓝 s] B) (ha : a=ᶠ[𝓝 s] A) :
    ∀ j p : ℕ,
      manuscriptExpParamCoeff b a j p=ᶠ[𝓝 s] manuscriptExpParamCoeff B A j p := by
  intro j
  induction j with
  | zero =>
    intro p
    cases p with
    | zero => exact ha
    | succ p => exact Filter.EventuallyEq.rfl
  | succ j ih =>
    intro p
    have hD (k : ℕ) := (ih k).deriv
    cases p with
    | zero =>
      filter_upwards [hD 0] with t ht
      change deriv (manuscriptExpParamCoeff b a j 0) t + 0 =
        deriv (manuscriptExpParamCoeff B A j 0) t + 0
      simpa only [add_zero] using ht
    | succ p =>
      filter_upwards [hD (p+1),hb.deriv,ih p] with t h₁ h₂ h₃
      change deriv (manuscriptExpParamCoeff b a j (p+1)) t+
          Complex.ofReal (deriv b t)*manuscriptExpParamCoeff b a j p t =
        deriv (manuscriptExpParamCoeff B A j (p+1)) t+
          Complex.ofReal (deriv B t)*manuscriptExpParamCoeff B A j p t
      rw [h₁,h₂,h₃]

end TuranConvex
