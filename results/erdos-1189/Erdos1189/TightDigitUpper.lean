module
public import Erdos1189.TightPrimeExchange
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

theorem firstPrimeCost_le (N:ℕ) : (∑ p∈N.primeFactors,(p-1))≤primePowerCost N := by
  unfold primePowerCost
  rw [Nat.support_factorization]
  apply sum_le_sum
  intro p hp
  have hmem : p∈N.factorization.support:=by rwa [Nat.support_factorization]
  have hf := Finsupp.mem_support_iff.mp hmem
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (p-1) (show 1≤N.factorization p by omega)

theorem primeCost_cast (P:Finset ℕ) (hp:∀ p∈P,1≤p) :
    (∑ p∈P,((p:ℚ)-1))=(((∑ p∈P,(p-1:ℕ)):ℕ):ℚ) := by
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro p h
  rw [Nat.cast_sub (hp p h),Nat.cast_one]

/-- The exact finite upper comparison for the true digit charge, with the
only tail on primes beyond y. The first-power budget is the actual F(N). -/
theorem tight_digit_upper (N y k : ℕ) (hy:2≤y) (hcost:primePowerCost N≤k) :
    digitHarmonicSum N≤
      (∑ p∈Nat.primesLE y,fullPrimeDigitWeight p)+
      firstDigitCostRate y*((k:ℚ)-((∑ p∈Nat.primesLE y,(p-1:ℕ)):ℕ))+
      ∑ p∈N.primeFactors\Nat.primesLE y,firstDigitCostRate p := by
  classical
  let A:=Nat.primesLE y
  let B:=N.primeFactors
  have hA : ∀ p∈A,2≤p:=fun p hp=>(Nat.prime_of_mem_primesLE hp).two_le
  have hB : ∀ p∈B,2≤p:=fun p hp=>(Nat.prime_of_mem_primeFactors hp).two_le
  have hFirst := firstDigitWeight_exchange A B y hy (fun p hp=>by
    rcases mem_union.mp hp with hp|hp
    · exact hA p hp
    · exact hB p hp) (fun _ hp=>(Nat.mem_primesLE.mp hp).1) (fun p hp=>by
    obtain ⟨hpB,hpA⟩:=mem_sdiff.mp hp
    by_contra h
    exact hpA (Nat.mem_primesLE.mpr ⟨(lt_of_not_ge h).le,Nat.prime_of_mem_primeFactors hpB⟩))
  have hBudget : (∑ p∈B,((p:ℚ)-1))≤(k:ℚ) := by
    rw [primeCost_cast B (fun p hp=>(by have h:=hB p hp;omega))]
    exact_mod_cast (firstPrimeCost_le N).trans hcost
  have hCostA := primeCost_cast A (fun p hp=> (by have h:=hA p hp;omega : 1≤p))
  rw [hCostA] at hFirst
  have hFirst' : (∑ p∈B,firstDigitWeight p)≤(∑ p∈A,firstDigitWeight p)+
      firstDigitCostRate y*((k:ℚ)-((∑ p∈A,(p-1:ℕ)):ℕ)) := by
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_right hBudget (((∑ p∈A,(p-1:ℕ)):ℕ):ℚ)) (firstDigitCostRate_nonneg hy)
    linarith
  have hTail : (∑ p∈B,firstDigitCostRate p)≤(∑ p∈A,firstDigitCostRate p)+
      ∑ p∈B\A,firstDigitCostRate p := by
    have hCommon:(∑ p∈B∩A,firstDigitCostRate p)≤∑ p∈A,firstDigitCostRate p:=
      sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p hp _=>firstDigitCostRate_nonneg (hA p hp))
    have hSplit:(∑ p∈B\A,firstDigitCostRate p)+(∑ p∈B∩A,firstDigitCostRate p)=∑ p∈B,firstDigitCostRate p:=by
      rw [←Finset.sum_union (Finset.disjoint_sdiff_inter B A),Finset.sdiff_union_inter]
    linarith
  have hDigits : digitHarmonicSum N≤∑ p∈B,fullPrimeDigitWeight p := by
    rw [digitHarmonicSum_eq]
    exact sum_le_sum (fun p hp=>primeDigitHarmonic_le_full p (N.factorization p) (hB p hp))
  have hSplitA:(∑ p∈A,fullPrimeDigitWeight p)=(∑ p∈A,firstDigitWeight p)+(∑ p∈A,firstDigitCostRate p) := by
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun p hp=>fullPrimeDigitWeight_split (hA p hp))
  have hSplitB:(∑ p∈B,fullPrimeDigitWeight p)=(∑ p∈B,firstDigitWeight p)+(∑ p∈B,firstDigitCostRate p) := by
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun p hp=>fullPrimeDigitWeight_split (hB p hp))
  change _≤(∑ p∈A,fullPrimeDigitWeight p)+firstDigitCostRate y*((k:ℚ)-((∑ p∈A,(p-1:ℕ)):ℕ))+
    ∑ p∈B\A,firstDigitCostRate p
  rw [hSplitA]
  rw [hSplitB] at hDigits
  linarith

end Erdos1189
