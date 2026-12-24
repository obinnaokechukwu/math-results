module

public import TuranConvex.ManuscriptExponentialParameterDerivativeFrequencyPolynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Filter
open scoped Topology BigOperators
namespace TuranConvex

/-- Exact local transport of the actual parameter derivatives. A
fixed pole offset becomes an untouched exponential factor, and
each differentiated phase factor carries the actual annular
frequency z*λ. No derivative of the spatial mask or R is taken. -/
public theorem manuscript_local_affine_phase_parameter_derivative
    (q b : ℝ → ℝ) (A a : ℝ → ℂ) (s ε scale : ℝ) (z : ℂ)
    (hb : ∀ n : ℕ, ContDiff ℝ n b) (ha : ∀ n : ℕ, ContDiff ℝ n a)
    (hq : q =ᶠ[𝓝 s] fun u => ε+scale*b u) (hA : A =ᶠ[𝓝 s] a) (j : ℕ) :
    iteratedDeriv j (fun u => Complex.exp (z*Complex.ofReal (q u))*A u) s =
      Complex.exp (z*Complex.ofReal ε)*
        (Complex.exp ((z*Complex.ofReal scale)*Complex.ofReal (b s))*
          (∑ p ∈ Finset.range (j+1),
            (z*Complex.ofReal scale)^p*manuscriptExpParamCoeff b a j p s)) := by
  let c := Complex.exp (z*Complex.ofReal ε)
  let f := fun u : ℝ => Complex.exp ((z*Complex.ofReal scale)*Complex.ofReal (b u))*a u
  have hEvent : (fun u => Complex.exp (z*Complex.ofReal (q u))*A u) =ᶠ[𝓝 s]
      (fun u => c*f u) := by
    filter_upwards [hq,hA] with u hu hAu
    change q u=ε+scale*b u at hu
    rw [hu,hAu,Complex.ofReal_add,Complex.ofReal_mul,mul_add,← mul_assoc,Complex.exp_add]
    change c*Complex.exp ((z*Complex.ofReal scale)*Complex.ofReal (b u))*a u=c*f u
    rw [show f u=Complex.exp ((z*Complex.ofReal scale)*Complex.ofReal (b u))*a u from rfl,mul_assoc]
  calc
    _ = iteratedDeriv j (fun u => c*f u) s := (hEvent.iteratedDeriv j).eq_of_nhds
    _ = c*iteratedDeriv j f s := iteratedDeriv_const_mul_field c f
    _ = _ := congrArg (fun u : ℂ => c*u)
      ((manuscript_exponential_parameter_derivative_frequency_polynomial b a hb ha j).2.2
        (z*Complex.ofReal scale) s)

end TuranConvex
