module
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

/-- The exact available integers at a natural cutoff, using the equivalent
integer test p² ≤ X for each actual prime divisor. -/
def availableModuli (X : ℕ) : Finset ℕ :=
  (Icc 2 X).filter (fun n => ∀ p ∈ n.primeFactors, p*p ≤ X)

/-- Actual primes strictly above the square-root cutoff. -/
def largePrimes (X : ℕ) : Finset ℕ :=
  (Icc 2 X).filter (fun p => p.Prime ∧ X < p*p)

/-- Positive multiples of this prime at the cutoff. -/
def largeMultiples (X p : ℕ) : Finset ℕ :=
  (Icc 1 (X/p)).image (fun j => p*j)

/-- The paper's disjointness observation, derived from primality and
divisibility: two distinct large primes cannot both divide n ≤ X. -/
theorem unique_large_prime {X n p q : ℕ}
    (hn : 0<n) (hnX : n≤X) (hp : p.Prime) (hq : q.Prime)
    (hpn : p∣n) (hqn : q∣n) (hpX : X<p*p) (hqX : X<q*q) : p=q := by
  by_contra hne
  have hprod : p*q≤n := Nat.le_of_dvd hn (Nat.Prime.dvd_mul_of_dvd_ne hne hp hq hpn hqn)
  rcases le_total p q with h|h
  · have h' : p*p≤p*q := Nat.mul_le_mul_left p h
    omega
  · have h' : q*q≤p*q := Nat.mul_le_mul_right q h
    omega

theorem mem_largeMultiples {X p n : ℕ} (hp : 0<p) :
    n ∈ largeMultiples X p ↔ 0<n ∧ n≤X ∧ p∣n := by
  constructor
  · intro hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    refine ⟨Nat.mul_pos hp (by omega),?_,dvd_mul_right p j⟩
    exact (Nat.le_div_iff_mul_le hp).mp hj2 |> fun h => by simpa [Nat.mul_comm] using h
  · rintro ⟨hn,hX,⟨j,rfl⟩⟩
    apply mem_image.mpr
    refine ⟨j,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
    · by_contra h
      have hj : j=0 := by omega
      simp [hj] at hn
    · apply (Nat.le_div_iff_mul_le hp).mpr
      simpa [Nat.mul_comm] using hX

theorem largeMultiples_subset {X p : ℕ} (hp : p ∈ largePrimes X) :
    largeMultiples X p ⊆ Icc 2 X := by
  intro n hn
  have hp' := (mem_filter.mp hp).2.1
  obtain ⟨hn0,hnX,hpdiv⟩ := (mem_largeMultiples hp'.pos).mp hn
  exact mem_Icc.mpr ⟨hp'.two_le.trans (Nat.le_of_dvd hn0 hpdiv),hnX⟩

theorem largeMultiples_pairwiseDisjoint (X : ℕ) :
    (↑(largePrimes X) : Set ℕ).PairwiseDisjoint (largeMultiples X) := by
  intro p hp q hq hne
  change p∈largePrimes X at hp
  change q∈largePrimes X at hq
  obtain ⟨hpp,hpX⟩ := (mem_filter.mp hp).2
  obtain ⟨hqq,hqX⟩ := (mem_filter.mp hq).2
  apply Finset.disjoint_left.mpr
  intro n hn hn'
  obtain ⟨hn0,hnX,hpn⟩ := (mem_largeMultiples hpp.pos).mp hn
  have hqn := ((mem_largeMultiples hqq.pos).mp hn').2.2
  exact hne (unique_large_prime hn0 hnX hpp hqq hpn hqn hpX hqX)

/-- Removing the disjoint large-prime multiples removes exactly the
unavailable integers, not just a numerically similar set. -/
theorem availableModuli_sdiff (X : ℕ) :
    availableModuli X = Icc 2 X \ (largePrimes X).biUnion (largeMultiples X) := by
  ext n
  rw [availableModuli,mem_filter,mem_sdiff,mem_biUnion]
  constructor
  · rintro ⟨hn,hsmall⟩
    refine ⟨hn,?_⟩
    rintro ⟨p,hp,hnp⟩
    obtain ⟨hpp,hpX⟩ := (mem_filter.mp hp).2
    have hpd := ((mem_largeMultiples hpp.pos).mp hnp).2.2
    have hn0 : n≠0 := by have := (mem_Icc.mp hn).1; omega
    exact (not_lt_of_ge (hsmall p (hpp.mem_primeFactors hpd hn0))) hpX
  · rintro ⟨hn,hnlarge⟩
    refine ⟨hn,?_⟩
    intro p hp
    by_contra h
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hn' := mem_Icc.mp hn
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hpm : p∈largePrimes X :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.two_le,(Nat.le_of_mem_primeFactors hp).trans hn'.2⟩,hpp,by omega⟩
    exact hnlarge ⟨p,hpm,(mem_largeMultiples hpp.pos).mpr ⟨by omega,hn'.2,hpn⟩⟩

theorem card_largeMultiples {X p : ℕ} (hp : 0<p) :
    (largeMultiples X p).card = X/p := by
  unfold largeMultiples
  rw [card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hp h),Nat.card_Icc,Nat.add_sub_cancel]

/-- The exact floor-sum formula from Lemma available. -/
theorem availableModuli_card (X : ℕ) :
    (availableModuli X).card = X-1-∑ p ∈ largePrimes X, X/p := by
  have hsub : (largePrimes X).biUnion (largeMultiples X) ⊆ Icc 2 X := by
    intro n hn
    obtain ⟨p,hp,hnp⟩ := mem_biUnion.mp hn
    exact largeMultiples_subset hp hnp
  rw [availableModuli_sdiff,card_sdiff_of_subset hsub,card_biUnion (largeMultiples_pairwiseDisjoint X)]
  have hcard : (Icc 2 X).card=X-1 := by rw [Nat.card_Icc];omega
  rw [hcard]
  congr 1
  apply sum_congr rfl
  intro p hp
  exact card_largeMultiples (mem_filter.mp hp).2.1.pos

noncomputable def cutoffHarmonic (X : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 X, (1:ℝ)/(j:ℝ)

noncomputable def reciprocalMass (S : Finset ℕ) : ℝ :=
  ∑ n ∈ S, (1:ℝ)/(n:ℝ)

theorem largeMultiples_mass {X p : ℕ} (hp : 0<p) :
    reciprocalMass (largeMultiples X p) = cutoffHarmonic (X/p)/(p:ℝ) := by
  unfold reciprocalMass largeMultiples cutoffHarmonic
  rw [sum_image,Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [Nat.cast_mul,div_eq_mul_inv,one_mul,mul_inv_rev]
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp h

/-- Exact reciprocal-mass decomposition before writing the harmonic
sum from 2 as H(X) − 1. -/
theorem availableModuli_mass_add (X : ℕ) :
    reciprocalMass (availableModuli X) +
      (∑ p ∈ largePrimes X, cutoffHarmonic (X/p)/(p:ℝ)) =
      reciprocalMass (Icc 2 X) := by
  have hsub : (largePrimes X).biUnion (largeMultiples X) ⊆ Icc 2 X := by
    intro n hn
    obtain ⟨p,hp,hnp⟩ := mem_biUnion.mp hn
    exact largeMultiples_subset hp hnp
  have hsum : reciprocalMass ((largePrimes X).biUnion (largeMultiples X)) =
      ∑ p ∈ largePrimes X, cutoffHarmonic (X/p)/(p:ℝ) := by
    unfold reciprocalMass
    rw [Finset.sum_biUnion (largeMultiples_pairwiseDisjoint X)]
    apply sum_congr rfl
    intro p hp
    exact largeMultiples_mass (mem_filter.mp hp).2.1.pos
  rw [availableModuli_sdiff,←hsum]
  exact Finset.sum_sdiff hsub

theorem availableModuli_mass {X : ℕ} (hX : 1≤X) :
    reciprocalMass (availableModuli X) = cutoffHarmonic X - 1 -
      ∑ p ∈ largePrimes X, cutoffHarmonic (X/p)/(p:ℝ) := by
  have hi : insert 1 (Icc 2 X : Finset ℕ) = Icc 1 X := by
    ext n
    rw [mem_insert,mem_Icc,mem_Icc]
    omega
  have hh : cutoffHarmonic X=1+reciprocalMass (Icc 2 X) := by
    unfold cutoffHarmonic reciprocalMass
    rw [←hi,Finset.sum_insert (by simp)]
    norm_num
  linarith [availableModuli_mass_add X]

end Erdos1189
