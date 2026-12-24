module
public import Turan.Standalone.PoissonComplexHalfLine
public import Turan.Standalone.PoissonRealNegation
public import Turan.Standalone.PoissonDampedPhase

open MeasureTheory Set

namespace TuranLiteralPoisson

public theorem poisson_damped_fourier_one_dimension (a w : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => (Real.exp (-a * |x|) : ℂ) * Complex.exp (↑(-w * x) * Complex.I)) ∧
    (∫ x : ℝ, (Real.exp (-a * |x|) : ℂ) * Complex.exp (↑(-w * x) * Complex.I)) =
      ((2 * a / (a ^ 2 + w ^ 2) : ℝ) : ℂ) := by
  let c : ℂ := (a : ℂ) + (w : ℂ) * Complex.I
  let e : ℂ := (a : ℂ) - (w : ℂ) * Complex.I
  have hc : c.re = a := by simp [c, Complex.add_re, Complex.mul_re]
  have he : e.re = a := by simp [e, Complex.sub_re, Complex.mul_re]
  have hrhs := exp_complex_integrable_and_integral_Ioi_zero
    (c := -c) (by simpa only [Complex.neg_re, hc] using neg_lt_zero.mpr ha)
  have hlhs := exp_complex_integrable_and_integral_Ioi_zero
    (c := -e) (by simpa only [Complex.neg_re, he] using neg_lt_zero.mpr ha)
  let f : ℝ → ℂ := damped1D a w
  have hplus : EqOn f (fun x : ℝ => Complex.exp (-c * (x : ℂ))) (Ioi (0 : ℝ)) :=
    fun x hx => (damped1D_phase a w x (le_of_lt hx)).1
  have hminus : EqOn (fun x : ℝ => f (-x))
      (fun x : ℝ => Complex.exp (-e * (x : ℂ))) (Ioi (0 : ℝ)) :=
    fun x hx => (damped1D_phase a w x (le_of_lt hx)).2
  obtain ⟨hI, heq⟩ := real_integral_split_by_negation f
    ((integrableOn_congr_fun hplus measurableSet_Ioi).mpr hrhs.1)
    ((integrableOn_congr_fun hminus measurableSet_Ioi).mpr hlhs.1)
  change Integrable f ∧ (∫ x, f x) = _
  refine ⟨hI, ?_⟩
  rw [heq, setIntegral_congr_fun measurableSet_Ioi hplus,
    setIntegral_congr_fun measurableSet_Ioi hminus, hrhs.2, hlhs.2,
    neg_div_neg_eq (1 : ℂ) c, neg_div_neg_eq (1 : ℂ) e]
  change 1 / ((a : ℂ) + (w : ℂ) * Complex.I) +
    1 / ((a : ℂ) - (w : ℂ) * Complex.I) = _
  exact cauchy_weight_rational_pair a w ha
end TuranLiteralPoisson
