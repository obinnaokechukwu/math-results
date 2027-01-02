module
public import Erdos1189.AvailableCount
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

/-- A genuine finite reindexing of divisible pairs, over the actual
divisor sets. This is the factorial floor identity in Mertens' proof. -/
theorem sum_log_floor_mangoldt (N : ℕ) :
    (∑ n ∈ Icc 1 N, Real.log (n:ℝ)) =
      ∑ d ∈ Icc 1 N, (N/d:ℕ) * ArithmeticFunction.vonMangoldt d := by
  classical
  have hfilter (n : ℕ) (hn : n∈Icc 1 N) :
      n.divisors=(Icc 1 N).filter (fun d=>d∣n) := by
    have hn' := mem_Icc.mp hn
    ext d
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    constructor
    · rintro ⟨hd,h0⟩
      have hd0 : 0<d := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd,h0⟩)
      exact ⟨⟨hd0,(Nat.le_of_dvd (by omega) hd).trans hn'.2⟩,hd⟩
    · rintro ⟨_,hd⟩
      exact ⟨hd,by omega⟩
  have hm (d : ℕ) (hd : d∈Icc 1 N) :
      (Icc 1 N).filter (fun n=>d∣n)=largeMultiples N d := by
    have hd' := (mem_Icc.mp hd).1
    ext n
    rw [mem_filter,mem_Icc,mem_largeMultiples (by omega:0<d)]
    constructor
    · rintro ⟨⟨hn,hnN⟩,hdn⟩
      exact ⟨by omega,hnN,hdn⟩
    · rintro ⟨hn,hnN,hdn⟩
      exact ⟨⟨by omega,hnN⟩,hdn⟩
  calc
    _ = ∑ n∈Icc 1 N, ∑ d∈Icc 1 N, if d∣n then ArithmeticFunction.vonMangoldt d else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [←ArithmeticFunction.vonMangoldt_sum, hfilter n hn, sum_filter]
    _ = ∑ d∈Icc 1 N, ∑ n∈Icc 1 N, if d∣n then ArithmeticFunction.vonMangoldt d else 0 :=
      sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [←sum_filter,hm d hd,Finset.sum_const,card_largeMultiples (by have := (mem_Icc.mp hd).1;omega),nsmul_eq_mul]

noncomputable def mangoldtHarmonic (N : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 N, ArithmeticFunction.vonMangoldt d/(d:ℝ)

/-- Exact nonnegative error bounds for replacing each floor N/d by N/d
in the real numbers. No prime number theorem is involved. -/
theorem mangoldt_floor_error (N : ℕ) :
    (∑ n ∈ Icc 1 N, Real.log (n:ℝ)) ≤ (N:ℝ)*mangoldtHarmonic N ∧
    (N:ℝ)*mangoldtHarmonic N ≤
      (∑ n ∈ Icc 1 N, Real.log (n:ℝ)) + ∑ d ∈ Icc 1 N, ArithmeticFunction.vonMangoldt d := by
  have hfloor (d : ℕ) (hd : d∈Icc 1 N) :
      ((N/d:ℕ):ℝ)≤(N:ℝ)/(d:ℝ) ∧ (N:ℝ)/(d:ℝ)≤((N/d:ℕ):ℝ)+1 := by
    have hd0 : 0<d := (mem_Icc.mp hd).1
    have hdR : 0<(d:ℝ) := by exact_mod_cast hd0
    have h1 : (N/d)*d≤N := Nat.div_mul_le_self N d
    have h2 : N≤(N/d+1)*d := by
      have he : (N/d)*d + N%d=N := by simpa [Nat.mul_comm] using Nat.div_add_mod N d
      have hr := Nat.mod_lt N hd0
      rw [Nat.add_mul,Nat.one_mul]
      omega
    constructor
    · apply (le_div_iff₀ hdR).mpr
      exact_mod_cast h1
    · apply (div_le_iff₀ hdR).mpr
      exact_mod_cast h2
  rw [sum_log_floor_mangoldt,mangoldtHarmonic,Finset.mul_sum,←Finset.sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro d hd
    have h := mul_le_mul_of_nonneg_right (hfloor d hd).1 (@ArithmeticFunction.vonMangoldt_nonneg d)
    calc
      _ ≤ (N:ℝ)/(d:ℝ)*ArithmeticFunction.vonMangoldt d := h
      _ = _ := by ring
  · apply sum_le_sum
    intro d hd
    have h := mul_le_mul_of_nonneg_right (hfloor d hd).2 (@ArithmeticFunction.vonMangoldt_nonneg d)
    calc
      _ = (N:ℝ)/(d:ℝ)*ArithmeticFunction.vonMangoldt d := by ring
      _ ≤ _ := by linarith

end Erdos1189
