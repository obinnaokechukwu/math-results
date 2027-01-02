module
public import Erdos1189.ProperPrimePowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open Finset MeasureTheory
open scoped BigOperators

noncomputable def primeLogCoeff (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n:ℝ)/(n:ℝ) else 0

noncomputable def primeLogHarmonic (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊, primeLogCoeff p

theorem primeLogHarmonic_eq_prime_sum (x:ℝ) :
    primeLogHarmonic x =
      ∑ p ∈ (Icc 0 ⌊x⌋₊).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ) := by
  simp only [primeLogHarmonic,primeLogCoeff,sum_filter]

theorem primeLogHarmonic_measurable : Measurable primeLogHarmonic :=
  (measurable_of_countable (fun n:ℕ=>∑ p∈Icc 0 n,primeLogCoeff p)).comp Nat.measurable_floor

theorem primeLogHarmonic_add_proper (x:ℝ) :
    primeLogHarmonic x+properMangoldtHarmonic x = mangoldtHarmonic ⌊x⌋₊ := by
  unfold primeLogHarmonic properMangoldtHarmonic mangoldtHarmonic
  rw [←sum_add_distrib]
  calc
    _ = ∑ p∈Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt p/(p:ℝ) := by
      apply sum_congr rfl
      intro p hp
      by_cases h:p.Prime
      · simp [primeLogCoeff,properMangoldt,h,ArithmeticFunction.vonMangoldt_apply_prime h]
      · simp [primeLogCoeff,properMangoldt,h,div_eq_mul_inv,mul_comm]
    _ = _ := by
      rw [←add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
      have hi : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
        ext n
        rw [mem_Ioc,mem_Icc]
        exact and_congr Nat.succ_le_iff.symm Iff.rfl
      simp [hi]

theorem properMangoldtHarmonic_nonneg (x:ℝ) : 0≤properMangoldtHarmonic x := by
  unfold properMangoldtHarmonic
  exact sum_nonneg fun n _ => mul_nonneg (by positivity) (properMangoldt_nonneg n)

/-- First Mertens estimate with its absolute uniform error:
the actual prime weighted sum is log x + O(1). -/
theorem primeLogHarmonic_error :
    ∃ C:ℝ,0≤C ∧ ∀ x:ℝ,2≤x→|primeLogHarmonic x-Real.log x|≤C := by
  obtain ⟨K,hK,hproper⟩:=properMangoldtHarmonic_bounded
  refine ⟨K+Real.log 2+Real.log 4+5,by positivity,?_⟩
  intro x hx
  let N:=⌊x⌋₊
  have hN:1≤N := (Nat.one_le_floor_iff x).mpr (by linarith)
  have hNR:1≤(N:ℝ) := by exact_mod_cast hN
  have hN0:0<(N:ℝ) := by linarith
  have hx0:0<x := by linarith
  have hlo:(N:ℝ)≤x := Nat.floor_le hx0.le
  have hhi:x≤2*(N:ℝ) := by
    have hlt := Nat.lt_floor_add_one x
    change x<(N:ℝ)+1 at hlt
    linarith
  have hloglo:Real.log (N:ℝ)≤Real.log x:=Real.log_le_log hN0 hlo
  have hloghi:Real.log x≤Real.log 2+Real.log (N:ℝ) := by
    have h:=Real.log_le_log hx0 hhi
    rwa [Real.log_mul (by norm_num) hN0.ne'] at h
  obtain ⟨hm₁,hm₂⟩:=mangoldtHarmonic_log hN
  have hm:=primeLogHarmonic_add_proper x
  change primeLogHarmonic x+properMangoldtHarmonic x=mangoldtHarmonic N at hm
  have hp₁:=properMangoldtHarmonic_nonneg x
  have hp₂:=hproper x (by linarith)
  have h2:0≤Real.log 2:=Real.log_nonneg (by norm_num)
  have h4:0≤Real.log 4:=Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith

end Erdos1189
