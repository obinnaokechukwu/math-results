module
public import Erdos1189.RelaxedSmoothLower
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- Actual large primes in the period above the chosen smooth threshold. -/
noncomputable def relaxedLargePrimes (N k:ℕ) (Z:ℝ):Finset ℕ :=
  primeListInterval Z k ∩ N.primeFactors

theorem relaxedLargePrimes_cost (N k:ℕ) (Z:ℝ) (hN:N≠0) :
    (∑ p∈relaxedLargePrimes N k Z,(p-1))≤primePowerCost N := by
  classical
  unfold primePowerCost
  calc
    _≤∑ p∈relaxedLargePrimes N k Z,N.factorization p*(p-1):=by
      apply sum_le_sum
      intro p hp
      have hpf: p∈N.primeFactors:=(mem_inter.mp hp).2
      have hfac:0<N.factorization p:= (Nat.prime_of_mem_primeFactors hpf).factorization_pos_of_dvd hN (Nat.dvd_of_mem_primeFactors hpf)
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (p-1) hfac
    _≤_:=by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        rw [Nat.support_factorization]
        exact (mem_inter.mp hp).2
      · intro _ _ _;omega

theorem relaxedLargePrimes_reciprocal (N k:ℕ) (Z:ℝ) (hZ:1<Z)
    (hN:N∈relaxedPeriods k) :
    (∑ p∈relaxedLargePrimes N k Z,(p:ℝ)⁻¹)≤(k:ℝ)/(Z*(Z-1)) := by
  classical
  let P:=relaxedLargePrimes N k Z
  have hN':=mem_relaxedPeriods.mp hN
  have hBudget: (∑ p∈P,(p-1:ℕ))≤k:=by have h:=relaxedLargePrimes_cost N k Z hN'.1;rw [hN'.2.1] at h;change (∑ p∈relaxedLargePrimes N k Z,(p-1:ℕ))≤k;omega
  have hD:0<Z*(Z-1):=mul_pos (by linarith) (by linarith)
  calc
    _≤∑ p∈P,((p-1:ℕ):ℝ)/(Z*(Z-1)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpp,hpZ,_⟩:=(primeListInterval_mem (by linarith : 0≤Z) (Nat.cast_nonneg k)).mp (mem_inter.mp hp).1
      have hp0:0<(p:ℝ):=by exact_mod_cast hpp.pos
      rw [←one_div,Nat.cast_sub hpp.one_le,Nat.cast_one]
      apply (div_le_div_iff₀ hp0 hD).mpr
      nlinarith [mul_le_mul hpZ.le (show Z-1≤(p:ℝ)-1 by linarith) (by linarith : 0≤Z-1) hp0.le]
    _=(∑ p∈P,((p-1:ℕ):ℝ))/(Z*(Z-1)):=by rw [Finset.sum_div]
    _≤_:=div_le_div_of_nonneg_right (by exact_mod_cast hBudget) hD.le

/-- Split the genuine first divisors of a candidate period at k and at the
chosen prime cutoff; the large-prime cost is independent of irreducibility. -/
theorem relaxed_candidate_smooth_upper (k N:ℕ) (Z:ℝ) (hk:0<k)
    (hZ:Real.sqrt (k:ℝ)≤Z) (hZ1:1<Z) (hN:N∈relaxedPeriods k) :
    reciprocalMass (firstDivisors N k)≤reciprocalMass (smoothCutoffModuli k Z)+1+
      cutoffHarmonic k*((k:ℝ)/(Z*(Z-1))) := by
  classical
  let S:=firstDivisors N k
  let P:=relaxedLargePrimes N k Z
  have hN':=mem_relaxedPeriods.mp hN
  have hS:=firstDivisors_subset hN'.2.2
  have hc:=firstDivisors_card hN'.2.2
  have hk0:0<(k:ℝ):=by exact_mod_cast hk
  let B:=P.biUnion (largeMultiples k)
  have hlow:S.filter (fun n=>n≤k)⊆smoothCutoffModuli k Z∪B:=by
    intro n hn
    obtain ⟨hnS,hnk⟩:=mem_filter.mp hn
    obtain ⟨hn2,hnN,_⟩:=mem_nontrivialDivisors.mp (hS hnS)
    by_cases ha:n∈smoothCutoffModuli k Z
    · exact mem_union_left _ ha
    · have hI:n∈Icc 2 k:=mem_Icc.mpr ⟨hn2,hnk⟩
      rw [smoothCutoff_sdiff k Z hZ,mem_sdiff] at ha
      have hB : n∈(primeListInterval Z k).biUnion (largeMultiples k):=by
        by_contra hnot
        exact ha ⟨hI,hnot⟩
      obtain ⟨p,hp,hpn⟩:=mem_biUnion.mp hB
      have hpp := ((primeListInterval_mem (by linarith : 0≤Z) (Nat.cast_nonneg k)).mp hp).1
      have hd := ((mem_largeMultiples hpp.pos).mp hpn).2.2
      have hpP:p∈P:=mem_inter.mpr ⟨hp,hpp.mem_primeFactors (hd.trans hnN) hN'.1⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,hpP,hpn⟩)
  have hB : reciprocalMass B≤cutoffHarmonic k*(∑ p∈P,(p:ℝ)⁻¹) := by
    apply (reciprocalMass_biUnion_le P (largeMultiples k)).trans
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro p hp
    have hpp := ((primeListInterval_mem (by linarith : 0≤Z) (Nat.cast_nonneg k)).mp (mem_inter.mp hp).1).1
    rw [largeMultiples_mass hpp.pos,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold cutoffHarmonic
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans (Nat.div_le_self _ _)⟩
    · intro _ _ _; positivity
  have hlow' := (reciprocalMass_mono hlow).trans (reciprocalMass_union_le _ _)
  have hhi:reciprocalMass (S.filter (fun n=>¬n≤k))≤1 := by
    unfold reciprocalMass
    calc
      _≤∑ n ∈ S.filter (fun n=>¬n≤k), (1:ℝ)/(k:ℝ) := by
        apply sum_le_sum
        intro n hn
        exact one_div_le_one_div_of_le hk0 (by exact_mod_cast (lt_of_not_ge (mem_filter.mp hn).2).le)
      _=((S.filter (fun n=>¬n≤k)).card:ℝ)*((1:ℝ)/(k:ℝ)):=by simp [nsmul_eq_mul]
      _≤(k:ℝ)*((1:ℝ)/(k:ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcard:=card_filter_le S (fun n=>¬n≤k)
        change S.card=k at hc
        rw [hc] at hcard
        exact_mod_cast hcard
      _=1:=by field_simp
  have hfull : reciprocalMass (S.filter (fun n=>n≤k))+reciprocalMass (S.filter (fun n=>¬n≤k))=reciprocalMass S := by
    unfold reciprocalMass
    exact sum_filter_add_sum_filter_not S (fun n=>n≤k) _
  have hPrime := relaxedLargePrimes_reciprocal N k Z hZ1 hN
  have hH : 0≤cutoffHarmonic k:=by unfold cutoffHarmonic;positivity
  change (∑ p∈P,(p:ℝ)⁻¹)≤(k:ℝ)/(Z*(Z-1)) at hPrime
  have hFinal := mul_le_mul_of_nonneg_left hPrime hH
  change reciprocalMass S≤_
  linarith

end Erdos1189
