module
public import Erdos1189.MaxProduct
public import Erdos1189.PrimeDigitCost
public import Erdos1189.IntegerSimpson
public import Mathlib.Data.Fintype.BigOperators
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- Cost controls both the exponent and the prime label of every actual
factorization coordinate. -/
theorem factorization_bounds_cost (N k : ℕ) (hc : primePowerCost N≤k-1) :
    ∀ p, N.factorization p≤k ∧ (k<p → N.factorization p=0) := by
  intro p
  by_cases hz : N.factorization p=0
  · simp [hz]
  · have hpF : p∈N.factorization.support := Finsupp.mem_support_iff.mpr hz
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization N ▸ hpF)
    have h2 := hpP.two_le
    have hSingle : N.factorization p*(p-1)≤primePowerCost N := by
      unfold primePowerCost
      exact Finset.single_le_sum (f:=fun q=>N.factorization q*(q-1)) (fun _ _=>Nat.zero_le _) hpF
    have he : N.factorization p≤N.factorization p*(p-1) := by
      calc
        _ = N.factorization p*1 := by simp
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have hp : p-1≤N.factorization p*(p-1) := by
      calc
        _ = 1*(p-1) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    exact ⟨by omega,fun h => False.elim (by omega)⟩

theorem digit_card_le_cost (N : ℕ) : Fintype.card (Digit N)≤primePowerCost N := by
  rw [← digitCost_univ]
  unfold digitCost
  have h : (∑ i : Digit N, (1:ℕ)) ≤ ∑ i : Digit N,(digitAlphabet N i-1) := by
    apply Finset.sum_le_sum
    intro i _
    have := digitAlphabet_ge_two N i
    omega
  simpa using h

/-- The literal cost-bounded period roster injects into exponent vectors of
length k+1 with entries in 0,...,k. This gives exp(O(k log k)) choices,
not the crude exponential upper bound on the period itself. -/
theorem costUniverse_card_bound (k : ℕ) : (costUniverse k).card≤(k+1)^(k+1) := by
  classical
  let V := costUniverse k
  let f : V→(Fin (k+1)→Fin (k+1)) := fun N p=>
    ⟨N.val.factorization p.val,by
      have h := (factorization_bounds_cost N.val k ((mem_costUniverse k N.val).mp N.property).2 p.val).1
      omega⟩
  have hf : Function.Injective f := by
    intro N M he
    apply Subtype.ext
    have hN := (mem_costUniverse k N.val).mp N.property
    have hM := (mem_costUniverse k M.val).mp M.property
    apply Nat.eq_of_factorization_eq (by omega : N.val≠0) (by omega : M.val≠0)
    intro p
    by_cases hp : p≤k
    · let i : Fin (k+1) := ⟨p,by omega⟩
      exact congrArg Fin.val (congrFun he i)
    · exact ((factorization_bounds_cost N.val k hN.2 p).2 (by omega)).trans
        ((factorization_bounds_cost M.val k hM.2 p).2 (by omega)).symm
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,V] using hc

/-- Every actual common period of a k-row irreducible set lies in the
literal cost universe, since it is positive and not one. -/
theorem commonPeriod_mem_costUniverse (S : Finset ℕ) (hI : Irreducible S) (k : ℕ)
    (hcard : S.card=k) : commonPeriod S∈costUniverse k := by
  have hcost := irreducible_primePowerCost S hI
  obtain ⟨n,hn⟩ := coverable_nonempty hI.1
  have hN : 2≤commonPeriod S := (hI.1.1 n hn).trans (Nat.le_of_dvd (period_pos hI.1.1) (modulus_dvd_period hn))
  exact (mem_costUniverse k _).mpr ⟨hN,by omega⟩

end Erdos1189
