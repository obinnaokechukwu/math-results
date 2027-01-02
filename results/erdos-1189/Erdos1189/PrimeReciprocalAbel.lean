module
public import Erdos1189.PrimeLogHarmonic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset MeasureTheory intervalIntegral
open scoped BigOperators

noncomputable def primeReciprocalHarmonic (x:ℝ) : ℝ :=
  ∑ p ∈ (Icc 0 ⌊x⌋₊).filter Nat.Prime, (p:ℝ)⁻¹

noncomputable def mertensKernel (t:ℝ) : ℝ := t⁻¹/(Real.log t)^2

theorem mertensKernel_nonneg {t:ℝ} (ht:0<t) : 0≤mertensKernel t := by
  unfold mertensKernel
  positivity

theorem mertensKernel_measurable : Measurable mertensKernel := by
  unfold mertensKernel
  fun_prop

theorem mertensKernel_integrable_Ioi {x:ℝ} (hx:1<x) :
    IntegrableOn mertensKernel (Set.Ioi x) volume :=
  integrableOn_inv_div_log_sq_Ioi hx

theorem mertensKernel_integral_Ioi {x:ℝ} (hx:1<x) :
    ∫ t in Set.Ioi x,mertensKernel t = (Real.log x)⁻¹ :=
  integral_inv_div_log_sq_Ioi hx

private theorem invLog_diff {t:ℝ} (ht:1<t) :
    DifferentiableAt ℝ (fun u:ℝ=>(Real.log u)⁻¹) t := by
  have ht0:t≠0:=by linarith
  have hlog0:(Real.log t)≠0:=(Real.log_pos ht).ne'
  fun_prop

private theorem invLog_deriv_integrable (x:ℝ) :
    IntegrableOn (deriv (fun u:ℝ=>(Real.log u)⁻¹)) (Set.Icc 2 x) := by
  rw [Real.deriv_inv_log]
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have hpos:1<t:=by linarith [ht.1]
  have ht0:t≠0:=by linarith
  have hlog0:(Real.log t)^2≠0:=pow_ne_zero _ (Real.log_pos hpos).ne'
  exact ((continuousAt_id.inv₀ ht0).neg.div ((Real.continuousAt_log ht0).pow 2) hlog0).continuousWithinAt

/-- The finite Abel identity for the actual prime reciprocal sum. -/
theorem primeReciprocal_abel {x:ℝ} (hx:2≤x) :
    primeReciprocalHarmonic x =
      primeLogHarmonic x/Real.log x +
      ∫ t in 2..x, mertensKernel t*primeLogHarmonic t := by
  have hsum :
      primeReciprocalHarmonic x=
        ∑ n∈Icc 0 ⌊x⌋₊,(Real.log (n:ℝ))⁻¹*primeLogCoeff n := by
    unfold primeReciprocalHarmonic
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases hp:n.Prime
    · have hlog:(Real.log (n:ℝ))≠0:=Real.log_ne_zero_of_pos_of_ne_one
          (by exact_mod_cast hp.pos) (by exact_mod_cast hp.ne_one)
      have hn0:(n:ℝ)≠0:=by exact_mod_cast hp.ne_zero
      simp only [hp,ite_true,primeLogCoeff]
      field_simp
    · simp [hp,primeLogCoeff]
  rw [hsum,sum_mul_eq_sub_integral_mul₁ primeLogCoeff (by simp [primeLogCoeff])
    (by simp [primeLogCoeff]) x (fun t ht=>invLog_diff (by linarith [ht.1])) (invLog_deriv_integrable x)]
  change (Real.log x)⁻¹*primeLogHarmonic x -
      (∫ t in Set.Ioc 2 x, deriv (fun u:ℝ=>(Real.log u)⁻¹) t * primeLogHarmonic t) = _
  rw [←intervalIntegral.integral_of_le hx]
  simp only [Real.deriv_inv_log_apply,mertensKernel,neg_mul,intervalIntegral.integral_neg,
    sub_neg_eq_add,div_eq_mul_inv,mul_comm (Real.log x)⁻¹]

noncomputable def mertensErrorKernel (t:ℝ) : ℝ :=
  mertensKernel t*(primeLogHarmonic t-Real.log t)

theorem mertensErrorKernel_measurable : Measurable mertensErrorKernel :=
  mertensKernel_measurable.mul (primeLogHarmonic_measurable.sub Real.measurable_log)

/-- The genuine tail is integrable because the actual log-weighted prime
sum differs from log x by a bounded function. -/
theorem mertensErrorKernel_integrable (C:ℝ)
    (hC:∀ t:ℝ,2≤t→|primeLogHarmonic t-Real.log t|≤C) :
    IntegrableOn mertensErrorKernel (Set.Ioi 2) volume := by
  have hg := (mertensKernel_integrable_Ioi (x:=2) (by norm_num)).const_mul C
  apply Integrable.mono' hg mertensErrorKernel_measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change (2:ℝ)<t at ht
  have ht0:0<t:=by linarith
  unfold mertensErrorKernel
  rw [norm_mul,Real.norm_of_nonneg (mertensKernel_nonneg ht0),Real.norm_eq_abs,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC t ht.le) (mertensKernel_nonneg ht0)

theorem mertensErrorKernel_tail {C:ℝ}
    (hC:∀ t:ℝ,2≤t→|primeLogHarmonic t-Real.log t|≤C)
    {x:ℝ} (hx:2≤x) :
    |∫ t in Set.Ioi x,mertensErrorKernel t|≤C*(Real.log x)⁻¹ := by
  have hx1:1<x:=by linarith
  have hg := (mertensKernel_integrable_Ioi hx1).const_mul C
  have hnorm : ∀ᵐ t ∂volume.restrict (Set.Ioi x), ‖mertensErrorKernel t‖≤C*mertensKernel t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change x<t at ht
    have ht0:0<t:=by linarith
    unfold mertensErrorKernel
    rw [norm_mul,Real.norm_of_nonneg (mertensKernel_nonneg ht0),Real.norm_eq_abs,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC t (hx.trans ht.le)) (mertensKernel_nonneg ht0)
  have h := norm_integral_le_of_norm_le hg hnorm
  rw [MeasureTheory.integral_const_mul,mertensKernel_integral_Ioi hx1] at h
  exact h

end Erdos1189
