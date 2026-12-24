module
public import TuranConvex.ManuscriptAngularJetPolynomials
public import TuranConvex.ManuscriptExponentialParameterDerivativeFrequencyPolynomial
import TuranConvex.ManuscriptAngularJetPolynomialGenerators
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set Filter
open scoped Topology ContDiff
namespace TuranConvex

/-- The real coefficient recurrence underlying the same analytic
complex frequency expansion. It keeps actual parameter derivatives
and index p; no angle-dependent frequency-polynomial choice. -/
@[expose] public noncomputable def manuscriptRealExpParamCoeff
    (b a : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ :=
  Nat.rec (fun p => if p=0 then a else fun _ => 0)
    (fun _ c p s => deriv (c p) s+
      Nat.casesOn p 0 (fun q => deriv b s*c q s))

public theorem manuscript_real_exp_param_coeff_angular_jets {Θ : Type*} {d : ℕ}
    {W : Set (Fin d → ℝ)} {b a : Θ → (Fin d → ℝ) → ℝ → ℝ}
    (hb : ManuscriptAngularJetPolynomials W b)
    (ha : ManuscriptAngularJetPolynomials W a) :
    ∀ j p : ℕ, ManuscriptAngularJetPolynomials W
      (fun θ w => manuscriptRealExpParamCoeff (b θ w) (a θ w) j p) := by
  have hz : ManuscriptAngularJetPolynomials W (fun (_ : Θ) (_ : Fin d → ℝ) (_ : ℝ) => 0) := by
    simpa only [zero_mul] using
      manuscript_separated_angular_jet_polynomials W (fun (_ : Θ) (_ : ℝ) => 0) 0
        (fun _ _ => contDiffAt_const)
  intro j
  induction j with
  | zero =>
    intro p
    cases p with
    | zero => exact ha
    | succ p =>
      change ManuscriptAngularJetPolynomials W
        (fun θ w => if p+1=0 then a θ w else fun _ : ℝ => (0:ℝ))
      simpa only [ite_eq_right (Nat.succ_ne_zero p)] using hz
  | succ j ih =>
    intro p
    cases p with
    | zero =>
      change ManuscriptAngularJetPolynomials W (fun θ w s =>
        deriv (manuscriptRealExpParamCoeff (b θ w) (a θ w) j 0) s + 0)
      simpa only [add_zero] using (ih 0).deriv
    | succ p =>
      exact ((ih (p+1)).deriv).add (hb.deriv.mul (ih p))

/-- The polynomial bank above realizes the real values of the exact
complex recurrence on the same germs. -/
public theorem manuscript_actual_exp_param_complex_coeff_real_germ {Θ : Type*} {d : ℕ}
    {W : Set (Fin d → ℝ)} {b a : Θ → (Fin d → ℝ) → ℝ → ℝ}
    (hb : ManuscriptAngularJetPolynomials W b)
    (ha : ManuscriptAngularJetPolynomials W a)
    (θ : Θ) (w : Fin d → ℝ) (hw : w∈W) :
    ∀ j p : ℕ,
      manuscriptExpParamCoeff (b θ w) (fun s => Complex.ofReal (a θ w s)) j p
      =ᶠ[𝓝 (0:ℝ)] (fun s => Complex.ofReal (manuscriptRealExpParamCoeff (b θ w) (a θ w) j p s)) := by
  intro j
  induction j with
  | zero =>
    intro p
    cases p with
    | zero => exact Filter.EventuallyEq.rfl
    | succ p =>
      apply Filter.Eventually.of_forall
      intro s
      change (if p+1=0 then (fun t : ℝ => Complex.ofReal (a θ w t)) else fun _ : ℝ => (0:ℂ)) s =
        Complex.ofReal ((if p+1=0 then a θ w else fun _ : ℝ => (0:ℝ)) s)
      simp only [ite_eq_right (Nat.succ_ne_zero p),Complex.ofReal_zero]
  | succ j ih =>
    intro p
    have hD (k : ℕ) :
        deriv (manuscriptExpParamCoeff (b θ w) (fun s => Complex.ofReal (a θ w s)) j k)
        =ᶠ[𝓝 (0:ℝ)] (fun s => Complex.ofReal
          (deriv (manuscriptRealExpParamCoeff (b θ w) (a θ w) j k) s)) := by
      have hSm := (manuscript_real_exp_param_coeff_angular_jets hb ha j k).smooth θ w hw 1
      have hNear := hSm.eventually (by simp : (1:ℕ∞ω) ≠ ∞)
      filter_upwards [(ih k).deriv,hNear] with s h₁ h₂
      exact h₁.trans ((h₂.differentiableAt one_ne_zero).hasDerivAt.ofReal_comp).deriv
    cases p with
    | zero =>
      filter_upwards [hD 0] with s hs
      change deriv (manuscriptExpParamCoeff (b θ w) (fun t => Complex.ofReal (a θ w t)) j 0) s + 0 =
        Complex.ofReal (deriv (manuscriptRealExpParamCoeff (b θ w) (a θ w) j 0) s + 0)
      simpa only [add_zero] using hs
    | succ p =>
      filter_upwards [hD (p+1),ih p] with s h₁ h₂
      change deriv (manuscriptExpParamCoeff (b θ w) (fun t => Complex.ofReal (a θ w t)) j (p+1)) s +
        Complex.ofReal (deriv (b θ w) s) *
          manuscriptExpParamCoeff (b θ w) (fun t => Complex.ofReal (a θ w t)) j p s =
        Complex.ofReal (deriv (manuscriptRealExpParamCoeff (b θ w) (a θ w) j (p+1)) s +
          deriv (b θ w) s * manuscriptRealExpParamCoeff (b θ w) (a θ w) j p s)
      rw [h₁,h₂,Complex.ofReal_add,Complex.ofReal_mul]

end TuranConvex
