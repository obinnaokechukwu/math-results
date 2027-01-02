module
public import Erdos1189.MangoldtFloor
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Erdos1189
open Finset MeasureTheory intervalIntegral
open scoped BigOperators

noncomputable def properMangoldt (n : ℕ) : ℝ :=
  if n.Prime then 0 else ArithmeticFunction.vonMangoldt n

theorem properMangoldt_zero : properMangoldt 0=0 := by
  simp [properMangoldt]

theorem properMangoldt_nonneg (n : ℕ) : 0≤properMangoldt n := by
  unfold properMangoldt
  split_ifs
  · rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem properMangoldt_prefix (x : ℝ) :
    (∑ n ∈ Icc 0 ⌊x⌋₊, properMangoldt n)=Chebyshev.psi x-Chebyshev.theta x := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  calc
    _ = ∑ n ∈ Ioc 0 ⌊x⌋₊, properMangoldt n := by
      rw [←add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),properMangoldt_zero,zero_add]
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      by_cases hp:n.Prime <;> simp [properMangoldt,hp]

noncomputable def properMangoldtHarmonic (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, (n:ℝ)⁻¹ * properMangoldt n

private theorem inv_sq_integrable (x : ℝ) :
    IntegrableOn (fun t:ℝ=>(t^2)⁻¹) (Set.Icc 1 x) := by
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have ht0 : t≠0 := by linarith [ht.1]
  have hc : ContinuousAt (fun u:ℝ=>u^2) t := continuousAt_id.pow 2
  exact (hc.inv₀ (pow_ne_zero _ ht0)).continuousWithinAt

/-- Exact Abel decomposition of the proper-prime-power harmonic sum. -/
theorem properMangoldtHarmonic_abel {x : ℝ} (hx : 1≤x) :
    properMangoldtHarmonic x =
      x⁻¹*(Chebyshev.psi x-Chebyshev.theta x) +
      ∫ t in 1..x, (t^2)⁻¹ * (Chebyshev.psi t-Chebyshev.theta t) := by
  have hd : ∀ t∈Set.Icc 1 x, DifferentiableAt ℝ (fun t:ℝ=>t⁻¹) t := by
    intro t ht
    have ht0 : t≠0 := by linarith [ht.1]
    fun_prop
  have hi : IntegrableOn (deriv (fun t:ℝ=>t⁻¹)) (Set.Icc 1 x) := by
    rw [deriv_inv']
    exact (inv_sq_integrable x).neg
  unfold properMangoldtHarmonic
  rw [sum_mul_eq_sub_integral_mul₀ properMangoldt properMangoldt_zero x hd hi]
  simp_rw [properMangoldt_prefix,deriv_inv]
  rw [←intervalIntegral.integral_of_le hx]
  simp only [neg_mul,intervalIntegral.integral_neg,sub_neg_eq_add]

private theorem proper_integrable {x:ℝ} (hx:1≤x) :
    IntervalIntegrable (fun t:ℝ => (t^2)⁻¹*(Chebyshev.psi t-Chebyshev.theta t)) volume 1 x := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
  have h := integrableOn_mul_sum_Icc properMangoldt (m:=0) (a:=1) (b:=x)
    (by norm_num) (inv_sq_integrable x)
  simpa only [properMangoldt_prefix] using h

private theorem inv_sq_sqrt (t C:ℝ) (ht:0<t) :
    (t^2)⁻¹*(C*Real.sqrt t)=C*t^(-(3/2:ℝ)) := by
  have hp : (t^2)⁻¹=t^(-2:ℝ) := by
    rw [Real.rpow_neg ht.le]
    norm_num [Real.rpow_natCast]
  rw [hp,Real.sqrt_eq_rpow]
  calc
    _ = C*(t^(-2:ℝ)*t^(1/2:ℝ)) := by ring
    _ = _ := by rw [←Real.rpow_add ht];norm_num

/-- Removing proper powers from the Mangoldt harmonic sum has bounded
error. The absolute bound is obtained from stock Chebyshev O(sqrt x)
and an actual integrable t^(-3/2) tail, not from an assumed Mertens law. -/
theorem properMangoldtHarmonic_bounded :
    ∃ K:ℝ, 0≤K ∧ ∀ x:ℝ,1≤x→properMangoldtHarmonic x≤K := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let D:=max C 0
  have hD:0≤D := le_max_right _ _
  have hbound (t:ℝ) : Chebyshev.psi t-Chebyshev.theta t≤D*Real.sqrt t :=
    (hC t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  refine ⟨3*D,by positivity,?_⟩
  intro x hx
  have hx0:0<x := by linarith
  have hsqrt : Real.sqrt x≤x := by
    have hS:=Real.sq_sqrt hx0.le
    have h1 : 1≤Real.sqrt x := by
      have := Real.sqrt_le_sqrt hx
      simpa using this
    nlinarith
  have hterm : x⁻¹*(Chebyshev.psi x-Chebyshev.theta x)≤D := by
    calc
      _ ≤ x⁻¹*(D*Real.sqrt x) := mul_le_mul_of_nonneg_left (hbound x) (inv_nonneg.mpr hx0.le)
      _ ≤ x⁻¹*(D*x) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt hD) (inv_nonneg.mpr hx0.le)
      _ = D := by field_simp
  have hInt : IntervalIntegrable (fun t:ℝ => D*t^(-(3/2:ℝ))) volume 1 x := by
    apply ContinuousOn.intervalIntegrable_of_Icc hx
    intro t ht
    have ht0 : 0<t := by linarith [ht.1]
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (Or.inl ht0.ne'))).continuousWithinAt
  have hmono :
      (∫ t in 1..x,(t^2)⁻¹*(Chebyshev.psi t-Chebyshev.theta t))≤
        ∫ t in 1..x,D*t^(-(3/2:ℝ)) := by
    apply intervalIntegral.integral_mono_on hx (proper_integrable hx) hInt
    intro t ht
    have ht0:0<t := by linarith [ht.1]
    exact (mul_le_mul_of_nonneg_left (hbound t) (by positivity)).trans_eq (inv_sq_sqrt t D ht0)
  have hInt2 : (∫ t in 1..x,D*t^(-(3/2:ℝ)))≤2*D := by
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inr ⟨by norm_num,by rw [Set.uIcc_of_le hx];simp⟩)]
    norm_num
    have hn : 0≤x^(-(1/2:ℝ)) := Real.rpow_nonneg hx0.le _
    nlinarith
  rw [properMangoldtHarmonic_abel hx]
  linarith

end Erdos1189
