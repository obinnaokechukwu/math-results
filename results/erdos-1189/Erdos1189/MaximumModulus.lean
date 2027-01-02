module
public import Erdos1189.MaxProduct
public import Erdos1189.IntegerSimpson
public import Erdos1189.PureBinaryEscape
public import Erdos1189.ClassificationFamily
import Mathlib.Tactic.IntervalCases
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

theorem irreducible_period_nonbinary (S : Finset ℕ) (hI : Irreducible S) :
    ∀ a,commonPeriod S≠2^a := by
  intro a he
  apply not_coverable_of_binary_period S a (fun n hn=>he ▸ modulus_dvd_period hn)
  exact hI.1

theorem irreducible_size_ge_five (S : Finset ℕ) (hI : Irreducible S) :
    5≤S.card := by
  by_contra h
  have hcost := irreducible_primePowerCost S hI
  let N := commonPeriod S
  have hN : 0<N := period_pos hI.1.1
  change 1+primePowerCost N≤S.card at hcost
  have hNmax : N≤3*2^(4-3) :=
    maximum_period_bound (Nat.ne_of_gt hN) (irreducible_period_nonbinary S hI) (by decide) (by omega)
  have hN6 : N≤6 := hNmax
  let D := (Finset.Icc 2 N).filter fun n=>n∣N
  have hs : S⊆D := by
    intro n hn
    have hd : n∣N := modulus_dvd_period hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI.1.1 n hn,Nat.le_of_dvd hN hd⟩,hd⟩
  have hle := Finset.card_le_card hs
  have hD : D.card≤primePowerCost N := by
    change ((Finset.Icc 2 N).filter fun n=>n∣N).card≤primePowerCost N
    interval_cases N
    · rw [primePowerCost_one]; decide
    · rw [primePowerCost_prime (by decide : Nat.Prime 2)]; decide
    · rw [primePowerCost_prime (by decide : Nat.Prime 3)]; decide
    · rw [show (4:ℕ)=2^2 by decide,primePowerCost_pow_two]; decide
    · rw [primePowerCost_prime (by decide : Nat.Prime 5)]; decide
    · rw [show (6:ℕ)=2*3 by decide,primePowerCost_mul (by decide) (by decide),
        primePowerCost_prime (by decide : Nat.Prime 2),primePowerCost_prime (by decide : Nat.Prime 3)]
      decide
  omega

theorem no_small_covering_set (S : Finset ℕ) (hS : Coverable S) : 5≤S.card := by
  obtain ⟨T,hT,hI⟩:=exists_irreducible_subset S hS
  exact (irreducible_size_ge_five T hI).trans (Finset.card_le_card hT)

/-- True maximum as a uniform bound on every modulus of every irreducible
k-set. -/
theorem irreducible_modulus_bound (S : Finset ℕ) (hI : Irreducible S)
    (n : ℕ) (hn : n∈S) : n≤3*2^(S.card-3) := by
  have hN := period_pos hI.1.1
  have hcost := irreducible_primePowerCost S hI
  exact (Nat.le_of_dvd hN (modulus_dvd_period hn)).trans
    (maximum_period_bound (Nat.ne_of_gt hN) (irreducible_period_nonbinary S hI)
      (by have := irreducible_size_ge_five S hI; omega) (by omega))

theorem max_period_equality (S : Finset ℕ) (hI : Irreducible S)
    (htop : 3*2^(S.card-3)∈S) : commonPeriod S=3*2^(S.card-3) := by
  have hN := period_pos hI.1.1
  have hcost := irreducible_primePowerCost S hI
  exact Nat.le_antisymm (maximum_period_bound (Nat.ne_of_gt hN) (irreducible_period_nonbinary S hI)
      (by have := irreducible_size_ge_five S hI; omega) (by omega))
    (Nat.le_of_dvd hN (modulus_dvd_period htop))

theorem equalityModuli_top (p a : ℕ) (B : Finset ℕ) :
    heightModulus p true a∈equalityModuli p a B :=
  Finset.mem_image.mpr ⟨none,mark_mem_markedRows _ _,rfl⟩

theorem maximum_family (k : ℕ) (hk : 5≤k) (S : Finset ℕ) :
    (Irreducible S ∧ S.card=k ∧ 3*2^(k-3)∈S) ↔
      ∃ B : Finset ℕ,B⊆Finset.range (k-3) ∧ 2≤B.card ∧ S=equalityModuli 3 (k-3) B := by
  constructor
  · rintro ⟨hi,hc,htop⟩
    have hN0 := max_period_equality S hi (by rwa [hc])
    have hN : commonPeriod S=3*2^(k-3) := by simpa only [hc] using hN0
    have hD : ∀ n∈S,n∣heightModulus 3 true (k-3) := by
      intro n hn
      have h:=modulus_dvd_period hn
      rw [hN] at h
      simpa [heightModulus,Nat.mul_comm] using h
    have hTop : heightModulus 3 true (k-3)∈S := by
      simpa [heightModulus,Nat.mul_comm] using htop
    exact (classification 3 (k-3) (by decide) (by decide) S hi.1.1 hD hTop (by omega)).mp hi
  · rintro ⟨B,hB,hc,he⟩
    subst S
    refine ⟨equalityModuli_irreducible 3 (k-3) (by decide) (by decide) B hB hc,?_ ,?_⟩
    · have h:=equalityModuli_card 3 (k-3) (by decide) (by decide) B hB hc
      omega
    · simpa [heightModulus,Nat.mul_comm] using equalityModuli_top 3 (k-3) B

theorem max_exists (k : ℕ) (hk : 5≤k) :
    ∃ S : Finset ℕ, Irreducible S ∧ S.card=k ∧ 3*2^(k-3)∈S := by
  let B : Finset ℕ := {0,1}
  have hb : B⊆Finset.range (k-3) := by
    intro j hj
    simp [B] at hj
    exact Finset.mem_range.mpr (by rcases hj with h | h <;> omega)
  exact ⟨equalityModuli 3 (k-3) B,(maximum_family k hk _).mpr ⟨B,hb,by decide,rfl⟩⟩

end Erdos1189
