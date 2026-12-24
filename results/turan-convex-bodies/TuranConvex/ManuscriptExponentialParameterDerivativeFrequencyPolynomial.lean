module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open scoped BigOperators ContDiff
namespace TuranConvex

private theorem smoothDerivOfAll {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ n : ℕ, ContDiff ℝ n f) (n : ℕ) :
    ContDiff ℝ n (deriv f) := by
  have hCast : (n:ℕ∞ω)+1=((n+1:ℕ):ℕ∞ω) := by rw [Nat.cast_add,Nat.cast_one]
  have hd : ContDiff ℝ ((n:ℕ∞ω)+1) f := by rw [hCast]; exact hf (n+1)
  exact hd.deriv'

/-- The fixed frequency-polynomial coefficients through all orders.
Their recurrence is public for actual joint compactness estimates;
no choice depending on the angle or cap scale is introduced. -/
@[expose] public noncomputable def manuscriptExpParamCoeff
    (b : ℝ → ℝ) (a : ℝ → ℂ) : ℕ → ℕ → ℝ → ℂ :=
  Nat.rec (fun p => if p=0 then a else fun _ => 0)
    (fun _ c p s => deriv (c p) s+
      Nat.casesOn p 0 (fun q => Complex.ofReal (deriv b s)*c q s))

/-- Joint parameter derivative of the true oscillating exponential.
The coefficient functions are independent of the frequency z. Thus
when the real phase defect is ρ² b(s), take z=−i t ρ²: each of the
p differentiated phase factors carries exactly ρ², at all orders. -/
public theorem manuscript_exponential_parameter_derivative_frequency_polynomial
    (b : ℝ → ℝ) (a : ℝ → ℂ) (hb : ∀ n : ℕ, ContDiff ℝ n b)
    (ha : ∀ n : ℕ, ContDiff ℝ n a) :
    ∀ j : ℕ, let c := manuscriptExpParamCoeff b a j
      (∀ p n : ℕ, ContDiff ℝ n (c p)) ∧
      (∀ p : ℕ, j < p → c p=(fun _ => 0)) ∧
      ∀ (z : ℂ) (s : ℝ),
        iteratedDeriv j (fun x => Complex.exp (z*Complex.ofReal (b x))*a x) s =
          Complex.exp (z*Complex.ofReal (b s))*(∑ p ∈ Finset.range (j+1), z^p*c p s) := by
  intro j
  induction j with
  | zero =>
    let c := manuscriptExpParamCoeff b a 0
    refine ⟨?_,?_,?_⟩
    · intro p n
      change ContDiff ℝ n (if p=0 then a else fun _ : ℝ => (0:ℂ))
      by_cases hp : p=0
      · rw [ite_eq_left hp]
        exact ha n
      · rw [ite_eq_right hp]
        exact (contDiff_const : ContDiff ℝ n (fun _ : ℝ => (0:ℂ)))
    · intro p hp
      exact ite_eq_right (Nat.ne_of_gt hp)
    · intro z s
      rw [iteratedDeriv_zero]
      change Complex.exp (z*Complex.ofReal (b s))*a s =
        Complex.exp (z*Complex.ofReal (b s))*
          (∑ p ∈ Finset.range 1, z^p*(if p=0 then a else fun _ : ℝ => (0:ℂ)) s)
      rw [Finset.range_one,Finset.sum_singleton,ite_eq_left rfl,pow_zero,one_mul]
  | succ j ih =>
    let c := manuscriptExpParamCoeff b a j
    obtain ⟨hc,hZero,hcEq⟩ := ih
    let d := fun (p : ℕ) (s : ℝ) =>
      deriv (c p) s+Nat.casesOn p 0 (fun q => Complex.ofReal (deriv b s)*c q s)
    have hDz (p : ℕ) (hp : j<p) : deriv (c p)=(fun _ : ℝ => (0:ℂ)) := by
      have hz : c p=(fun _ : ℝ => (0:ℂ)) := hZero p hp
      rw [hz]
      funext s
      exact (hasDerivAt_const s (0:ℂ)).deriv
    change (∀ p n : ℕ, ContDiff ℝ n (d p)) ∧ (∀ p : ℕ, j+1<p → d p=(fun _ => 0)) ∧
      ∀ (z : ℂ) (s : ℝ),
        iteratedDeriv (j+1) (fun x => Complex.exp (z*Complex.ofReal (b x))*a x) s =
          Complex.exp (z*Complex.ofReal (b s))*(∑ p ∈ Finset.range (j+2), z^p*d p s)
    refine ⟨?_,?_,?_⟩
    · intro p n
      cases p with
      | zero =>
        change ContDiff ℝ n (fun x => deriv (c 0) x+0)
        simpa only [add_zero] using smoothDerivOfAll (hc 0) n
      | succ p =>
        exact (smoothDerivOfAll (hc (p+1)) n).add
          ((Complex.ofRealCLM.contDiff.comp (smoothDerivOfAll hb n)).mul (hc p n))
    · intro p hp
      funext s
      cases p with
      | zero => cases hp
      | succ p =>
        have hp' : j<p := Nat.lt_of_succ_lt_succ hp
        have hp'' : j<p+1 := Nat.lt_succ_of_lt hp'
        change deriv (c (p+1)) s+Complex.ofReal (deriv b s)*c p s=0
        have hz : c p=(fun _ : ℝ => (0:ℂ)) := hZero p hp'
        rw [hDz (p+1) hp'',hz,mul_zero,add_zero]
    · intro z s
      let e := fun x : ℝ => Complex.exp (z*Complex.ofReal (b x))
      let S := Finset.range (j+1)
      let u := fun x : ℝ => ∑ p ∈ S, z^p*c p x
      let B := Complex.ofReal (deriv b s)
      have hE : HasDerivAt e (e s*(z*B)) s :=
        ((((hb 1).differentiable one_ne_zero s).hasDerivAt.ofReal_comp).const_mul z).cexp
      have hEach (p : ℕ) : HasDerivAt (fun x => z^p*c p x) (z^p*deriv (c p) s) s := by
        have hcD : HasDerivAt (c p) (deriv (c p) s) s :=
          ((hc p 1).differentiable one_ne_zero s).hasDerivAt
        exact hcD.const_mul (z^p)
      have hU : HasDerivAt u (∑ p ∈ S, z^p*deriv (c p) s) s := by
        exact HasDerivAt.fun_sum (u := S) (fun p _ => hEach p)
      have hFun : iteratedDeriv j (fun x => e x*a x)=(fun x => e x*u x) :=
        funext (hcEq z)
      have hNext : (∑ p ∈ Finset.range (j+2), z^p*d p s) =
          (∑ p ∈ S, z^p*deriv (c p) s)+(z*B)*u s := by
        let R : ℕ → ℂ := fun p => Nat.casesOn p (0:ℂ) (fun q => B*c q s)
        have hSumR : (∑ p ∈ Finset.range (j+2), z^p*R p) = (z*B)*u s := by
          rw [Finset.sum_range_succ']
          simp only [show R 0=0 from rfl,show ∀ p, R (p+1)=B*c p s from fun _ => rfl,
            mul_zero,add_zero]
          change _=(z*B)*(∑ p ∈ S, z^p*c p s)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun p _ => by rw [pow_succ]; ring)
        have hSumD : (∑ p ∈ Finset.range (j+2), z^p*deriv (c p) s) =
            ∑ p ∈ S, z^p*deriv (c p) s := by
          rw [Finset.sum_range_succ,hDz (j+1) (Nat.lt_succ_self j),mul_zero,add_zero]
        calc
          _ = (∑ p ∈ Finset.range (j+2), z^p*deriv (c p) s)+
              (∑ p ∈ Finset.range (j+2), z^p*R p) := by
            simp only [d,R,B,mul_add,Finset.sum_add_distrib]
          _ = _ := by rw [hSumD,hSumR]
      change iteratedDeriv (j+1) (fun x => e x*a x) s =
        e s*(∑ p ∈ Finset.range (j+2), z^p*d p s)
      have hProd : HasDerivAt (fun x => e x*u x)
          ((e s*(z*B))*u s+e s*(∑ p ∈ S, z^p*deriv (c p) s)) s :=
        hE.mul hU
      rw [iteratedDeriv_succ,hFun,hProd.deriv,hNext]
      ring

end TuranConvex
