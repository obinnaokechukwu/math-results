module

public import TuranConvex.ManuscriptRealParamPartial
public import TuranConvex.ManuscriptExponentialParameterDerivativeFrequencyPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv

open scoped ContDiff
namespace TuranConvex

/-- Fixed joint coefficient recurrence, preserving all compact angular
and radius parameters. In particular no choice of a coefficient based
on direction is needed to obtain uniform bounds on an actual annulus. -/
@[expose] public noncomputable def manuscriptExpJointCoeff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ × E → ℝ) (a : ℝ × E → ℂ) : ℕ → ℕ → ℝ × E → ℂ :=
  Nat.rec (fun q => if q=0 then a else fun _ => 0)
    (fun _ c q x => manuscriptRealParamPartial (c q) x+
      Nat.casesOn q 0 (fun p => Complex.ofReal (manuscriptRealParamPartial b x)*c p x))

private theorem partialSmoothOfAll
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} (h : ∀ n : ℕ, ContDiff ℝ n f) (n : ℕ) :
    ContDiff ℝ n (manuscriptRealParamPartial f) :=
  manuscript_real_param_partial_contDiff n f (by
    rw [show (n:ℕ∞ω)+1=((n+1:ℕ):ℕ∞ω) by rw [Nat.cast_add,Nat.cast_one]]
    exact h (n+1))

public theorem manuscript_exp_joint_coeff_smooth_fibres
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ × E → ℝ) (a : ℝ × E → ℂ)
    (hb : ∀ n : ℕ, ContDiff ℝ n b) (ha : ∀ n : ℕ, ContDiff ℝ n a) :
    ∀ j : ℕ,
      (∀ q n : ℕ, ContDiff ℝ n (manuscriptExpJointCoeff b a j q)) ∧
      ∀ (q : ℕ) (s : ℝ) (u : E),
        manuscriptExpJointCoeff b a j q (s,u) =
          manuscriptExpParamCoeff (fun t => b (t,u)) (fun t => a (t,u)) j q s := by
  intro j
  induction j with
  | zero =>
    constructor
    · intro q n
      change ContDiff ℝ n (if q=0 then a else fun _ : ℝ × E => (0:ℂ))
      by_cases hq : q=0
      · rw [ite_eq_left hq]
        exact ha n
      · rw [ite_eq_right hq]
        exact (contDiff_const : ContDiff ℝ n (fun _ : ℝ × E => (0:ℂ)))
    · intro q s u
      change (if q=0 then a else fun _ : ℝ × E => (0:ℂ)) (s,u) =
        (if q=0 then (fun t : ℝ => a (t,u)) else fun _ : ℝ => (0:ℂ)) s
      by_cases hq : q=0
      · simp only [ite_eq_left hq]
      · simp only [ite_eq_right hq]
  | succ j ih =>
    let C := manuscriptExpJointCoeff b a j
    constructor
    · intro q n
      cases q with
      | zero =>
        change ContDiff ℝ n (fun x => manuscriptRealParamPartial (C 0) x+0)
        simpa only [add_zero] using partialSmoothOfAll (ih.1 0) n
      | succ q =>
        exact (partialSmoothOfAll (ih.1 (q+1)) n).add
          ((Complex.ofRealCLM.contDiff.comp (partialSmoothOfAll hb n)).mul (ih.1 q n))
    · intro q s u
      let c := manuscriptExpParamCoeff (fun t => b (t,u)) (fun t => a (t,u)) j
      have hD (p : ℕ) : manuscriptRealParamPartial (C p) (s,u)=deriv (c p) s := by
        have hx : DifferentiableAt ℝ (C p) (s,u) := (ih.1 p 1).differentiable one_ne_zero _
        rw [manuscript_real_param_partial_eq_deriv _ _ _ hx]
        exact congrArg (fun f : ℝ → ℂ => deriv f s) (funext (fun t => ih.2 p t u))
      have hDb : manuscriptRealParamPartial b (s,u)=deriv (fun t => b (t,u)) s :=
        manuscript_real_param_partial_eq_deriv _ _ _ ((hb 1).differentiable one_ne_zero _)
      cases q with
      | zero =>
        change manuscriptRealParamPartial (C 0) (s,u)+0=deriv (c 0) s+0
        rw [hD]
      | succ q =>
        change manuscriptRealParamPartial (C (q+1)) (s,u)+
          Complex.ofReal (manuscriptRealParamPartial b (s,u))*C q (s,u) =
          deriv (c (q+1)) s+Complex.ofReal (deriv (fun t => b (t,u)) s)*c q s
        rw [hD,hDb,show C q (s,u)=c q s from ih.2 q s u]

end TuranConvex
