module
public import Erdos1189.Basic
public import Erdos1189.InfiniteDivisorFamilies
public import Erdos1189.PrimePowerCost
public import Erdos1189.ReciprocalExchange
public import Mathlib.NumberTheory.Divisors
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- Membership in the shared canonical nontrivial-divisor roster. -/
theorem mem_nontrivialDivisors {N n : ℕ} :
    n∈nontrivialDivisors N ↔ 2≤n ∧ n∣N ∧ N≠0 := by
  unfold nontrivialDivisors
  simp only [Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn,hTop⟩,hd⟩
    exact ⟨hn,hd,by omega⟩
  · rintro ⟨hn,hd,hN⟩
    exact ⟨⟨hn,Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd⟩,hd⟩

/-- The literal divisor-minus-one view agrees with the canonical roster,
including N=0. -/
theorem nontrivialDivisors_eq_erase (N : ℕ) :
    nontrivialDivisors N=N.divisors.erase 1 := by
  ext n
  rw [mem_nontrivialDivisors,Finset.mem_erase,Nat.mem_divisors]
  constructor
  · rintro ⟨hn,hd,hN⟩
    exact ⟨by omega,hd,hN⟩
  · rintro ⟨hne,hd,hN⟩
    have hPos:=Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd,hN⟩)
    exact ⟨by omega,hd,hN⟩

theorem nontrivialDivisors_subset_of_dvd {M N : ℕ} (hN : N≠0) (hd : M∣N) :
    nontrivialDivisors M ⊆ nontrivialDivisors N := by
  intro n hn
  obtain ⟨hn2,hnM,_⟩:=mem_nontrivialDivisors.mp hn
  exact mem_nontrivialDivisors.mpr ⟨hn2,hnM.trans hd,hN⟩

/-- First `k` genuine divisors; defined as empty outside the applicable domain. -/
noncomputable def firstDivisors (N k : ℕ) : Finset ℕ :=
  if h:k≤(nontrivialDivisors N).card then firstElements (nontrivialDivisors N) k h else ∅

theorem firstDivisors_card {N k : ℕ} (h : k≤(nontrivialDivisors N).card) :
    (firstDivisors N k).card=k := by
  rw [firstDivisors,dite_eq_left h,firstElements_card]

theorem firstDivisors_subset {N k : ℕ} (h : k≤(nontrivialDivisors N).card) :
    firstDivisors N k⊆nontrivialDivisors N := by
  rw [firstDivisors,dite_eq_left h]
  exact firstElements_subset _ _ _

theorem firstDivisors_weight_max {N : ℕ} {S : Finset ℕ} (hS : S⊆nontrivialDivisors N) :
    reciprocalWeight S≤reciprocalWeight (firstDivisors N S.card) := by
  have hc := Finset.card_le_card hS
  rw [firstDivisors,dite_eq_left hc]
  exact firstElements_weight_max _ S hS (fun n hn=>by have h := (mem_nontrivialDivisors.mp hn).1;omega) hc

/-- All possible positive periods of exact relaxed cost and sufficient divisors.
The range bound is mathematically proved in `PrimePowerCost`. -/
def relaxedPeriods (k : ℕ) : Finset ℕ :=
  (Finset.range (2^(k-1)+1)).filter (fun N=>N≠0 ∧ primePowerCost N=k-1 ∧ k≤(nontrivialDivisors N).card)

theorem mem_relaxedPeriods {k N : ℕ} :
    N∈relaxedPeriods k ↔ N≠0 ∧ primePowerCost N=k-1 ∧ k≤(nontrivialDivisors N).card := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    have hb := le_two_pow_primePowerCost N
    rw [h.2.1] at hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩

noncomputable def relaxedWeights (k : ℕ) : Finset ℚ :=
  (relaxedPeriods k).image (fun N=>reciprocalWeight (firstDivisors N k))

/-- The paper's U(k) on its nonempty domain, with an irrelevant zero default. -/
noncomputable def relaxedDivisorValue (k : ℕ) : ℚ :=
  if h:(relaxedWeights k).Nonempty then (relaxedWeights k).max' h else 0

theorem relaxed_candidate_le {N k : ℕ} (hN : N∈relaxedPeriods k) :
    reciprocalWeight (firstDivisors N k) ≤ relaxedDivisorValue k := by
  have hm : reciprocalWeight (firstDivisors N k)∈relaxedWeights k := Finset.mem_image.mpr ⟨N,hN,rfl⟩
  rw [relaxedDivisorValue,dite_eq_left ⟨_,hm⟩]
  exact Finset.le_max' _ _ hm

theorem relaxed_attains {k : ℕ} (hk : (relaxedPeriods k).Nonempty) :
    ∃ N∈relaxedPeriods k, relaxedDivisorValue k=reciprocalWeight (firstDivisors N k) := by
  obtain ⟨N,hN⟩:=hk
  have hw : (relaxedWeights k).Nonempty := ⟨_,Finset.mem_image.mpr ⟨N,hN,rfl⟩⟩
  have hm := Finset.max'_mem (relaxedWeights k) hw
  obtain ⟨M,hM,hEq⟩:=Finset.mem_image.mp hm
  exact ⟨M,hM,by rw [relaxedDivisorValue,dite_eq_left hw,←hEq]⟩

/-- Exact finite relaxation from the Simpson inequality, with the same actual
S, genuine lcm and a larger period obtained only by adding powers of two. -/
theorem relaxed_from_simpson {S : Finset ℕ} (hS : ValidModuli S)
    (hcost : primePowerCost (commonPeriod S)≤S.card-1) :
    ∃ N∈relaxedPeriods S.card, commonPeriod S∣N ∧
      reciprocalWeight S≤reciprocalWeight (firstDivisors N S.card) := by
  obtain ⟨N,hN,hd,hF⟩:=primePowerCost_fill (Nat.ne_of_gt (period_pos hS)) hcost
  have hsub : S⊆nontrivialDivisors N := by
    intro n hn
    exact mem_nontrivialDivisors.mpr ⟨hS n hn,(modulus_dvd_period hn).trans hd,hN⟩
  exact ⟨N,mem_relaxedPeriods.mpr ⟨hN,hF,Finset.card_le_card hsub⟩,hd,firstDivisors_weight_max hsub⟩

theorem reciprocal_le_relaxed_from_simpson {S : Finset ℕ} (hS : ValidModuli S)
    (hcost : primePowerCost (commonPeriod S)≤S.card-1) :
    reciprocalWeight S≤relaxedDivisorValue S.card := by
  obtain ⟨N,hN,_,hw⟩:=relaxed_from_simpson hS hcost
  exact hw.trans (relaxed_candidate_le hN)

end Erdos1189
