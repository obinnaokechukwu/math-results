module
public import Erdos1189.AvailableMassError
public import Erdos1189.PrimeInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- Integers through k whose prime factors are at most the actual real Z. -/
noncomputable def smoothCutoffModuli (k : ℕ) (Z : ℝ) : Finset ℕ := by
  classical exact (Icc 2 k).filter (fun n=>∀ p∈n.primeFactors,(p:ℝ)≤Z)

theorem primeInterval_large_subset (k : ℕ) (Z : ℝ) (hZ:Real.sqrt (k:ℝ)≤Z) :
    primeListInterval Z k⊆largePrimes k := by
  intro p hp
  have hz0:0≤Z:=(Real.sqrt_nonneg _).trans hZ
  obtain ⟨hpp,hpZ,hpk⟩:=(primeListInterval_mem hz0 (Nat.cast_nonneg k)).mp hp
  have hsq : (k:ℝ)<(p:ℝ)^2 := (Real.sqrt_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp (hZ.trans_lt hpZ)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.two_le,by exact_mod_cast hpk⟩,hpp,?_⟩
  exact_mod_cast (show (k:ℝ)<(p:ℝ)*(p:ℝ) by simpa only [pow_two] using hsq)

/-- Genuine subtraction of the disjoint large-prime multiples. -/
theorem smoothCutoff_sdiff (k : ℕ) (Z : ℝ) (hZ:Real.sqrt (k:ℝ)≤Z) :
    smoothCutoffModuli k Z=Icc 2 k \ (primeListInterval Z k).biUnion (largeMultiples k) := by
  classical
  have hz0:0≤Z:=(Real.sqrt_nonneg _).trans hZ
  ext n
  rw [smoothCutoffModuli,mem_filter,mem_sdiff,mem_biUnion]
  constructor
  · rintro ⟨hn,hsmall⟩
    refine ⟨hn,?_⟩
    rintro ⟨p,hp,hnp⟩
    obtain ⟨hpp,hpZ,_⟩:=(primeListInterval_mem hz0 (Nat.cast_nonneg k)).mp hp
    have hpd:=((mem_largeMultiples hpp.pos).mp hnp).2.2
    have hn0:n≠0:=by have hh:2≤n:=(mem_Icc.mp hn).1;omega
    exact (not_le_of_gt hpZ) (hsmall p (hpp.mem_primeFactors hpd hn0))
  · rintro ⟨hn,hforbid⟩
    refine ⟨hn,?_⟩
    intro p hp
    by_contra h
    have hpp:=Nat.prime_of_mem_primeFactors hp
    have hn0:0<n:=by have hh:2≤n:=(mem_Icc.mp hn).1;omega
    have hpd:=Nat.dvd_of_mem_primeFactors hp
    have hpk:p≤k:=(Nat.le_of_dvd hn0 hpd).trans (mem_Icc.mp hn).2
    exact hforbid ⟨p,(primeListInterval_mem hz0 (Nat.cast_nonneg k)).mpr ⟨hpp,lt_of_not_ge h,by exact_mod_cast hpk⟩,
      (mem_largeMultiples hpp.pos).mpr ⟨hn0,(mem_Icc.mp hn).2,hpd⟩⟩

theorem smoothCutoff_mass (k : ℕ) (Z : ℝ) (hk:1≤k) (hZ:Real.sqrt (k:ℝ)≤Z) :
    reciprocalMass (smoothCutoffModuli k Z)=cutoffHarmonic k-1-
      ∑ p∈primeListInterval Z k,cutoffHarmonic (k/p)/(p:ℝ) := by
  classical
  let P:=primeListInterval Z k
  have hP:=primeInterval_large_subset k Z hZ
  have hsub : P.biUnion (largeMultiples k)⊆Icc 2 k := by
    intro n hn
    obtain ⟨p,hp,hpn⟩:=mem_biUnion.mp hn
    exact largeMultiples_subset (hP hp) hpn
  have hDis : (↑P:Set ℕ).PairwiseDisjoint (largeMultiples k) := by
    intro p hp q hq hne
    exact largeMultiples_pairwiseDisjoint k (hP hp) (hP hq) hne
  have hsum : reciprocalMass (P.biUnion (largeMultiples k)) =
      ∑ p∈P,cutoffHarmonic (k/p)/(p:ℝ) := by
    unfold reciprocalMass
    rw [Finset.sum_biUnion hDis]
    apply Finset.sum_congr rfl
    intro p hp
    exact largeMultiples_mass (mem_filter.mp (hP hp)).2.1.pos
  have hDiff : reciprocalMass (smoothCutoffModuli k Z)+reciprocalMass (P.biUnion (largeMultiples k))=
      reciprocalMass (Icc 2 k) := by
    rw [smoothCutoff_sdiff k Z hZ]
    exact Finset.sum_sdiff hsub
  have hi : insert 1 (Icc 2 k : Finset ℕ)=Icc 1 k := by
    ext n
    rw [mem_insert,mem_Icc,mem_Icc]
    omega
  have hh : cutoffHarmonic k=1+reciprocalMass (Icc 2 k) := by
    unfold cutoffHarmonic reciprocalMass
    rw [←hi,Finset.sum_insert (by simp)]
    norm_num
  rw [hsum] at hDiff
  change reciprocalMass (smoothCutoffModuli k Z)=cutoffHarmonic k-1-∑ p∈P,cutoffHarmonic (k/p)/(p:ℝ)
  linarith

end Erdos1189
