module
public import Erdos1189.AvailableMassError
public import Erdos1189.IntegerSimpson
public import Erdos1189.ReciprocalWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

theorem reciprocalMass_eq_weight (S:Finset ℕ) :
    reciprocalMass S=(reciprocalWeight S:ℝ) := by
  simp only [reciprocalMass,reciprocalWeight,one_div,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]

theorem reciprocalMass_mono {S T:Finset ℕ} (h:S⊆T) : reciprocalMass S≤reciprocalMass T := by
  rw [reciprocalMass_eq_weight,reciprocalMass_eq_weight]
  exact_mod_cast reciprocalWeight_mono h

/-- Actual primes above sqrt k occurring in the actual period, restricted
to those that could be divisors of a modulus at most k. -/
def periodWindow (S:Finset ℕ) (k:ℕ) : Finset ℕ :=
  largePrimes k ∩ (commonPeriod S).primeFactors

theorem periodWindow_cost (S:Finset ℕ) (hS:ValidModuli S) :
    (∑ p∈periodWindow S S.card, (p-1))≤primePowerCost (commonPeriod S) := by
  classical
  have hN:commonPeriod S≠0:=(period_pos hS).ne'
  unfold primePowerCost
  calc
    _ ≤ ∑ p∈periodWindow S S.card,(commonPeriod S).factorization p*(p-1) := by
      apply sum_le_sum
      intro p hp
      have hm := (mem_inter.mp hp).2
      have hfac:= (Nat.prime_of_mem_primeFactors hm).factorization_pos_of_dvd hN
        (Nat.dvd_of_mem_primeFactors hm)
      simpa using Nat.mul_le_mul_right (p-1) (show 1≤(commonPeriod S).factorization p by omega)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        rw [Nat.support_factorization]
        exact (mem_inter.mp hp).2
      · intro p hp hp'
        omega

theorem periodWindow_mass_bound (S:Finset ℕ) (hk:0<S.card) (hS:ValidModuli S) :
    reciprocalMass S≤ reciprocalMass (availableModuli S.card)+1+
      cutoffHarmonic S.card*(∑ p∈periodWindow S S.card,(p:ℝ)⁻¹) := by
  classical
  let k:=S.card
  let P:=periodWindow S k
  have hk0:0<(k:ℝ):=by exact_mod_cast hk
  have hlow : S.filter (fun n=>n≤k) ⊆
      availableModuli k ∪ P.biUnion (largeMultiples k) := by
    intro n hn
    obtain ⟨hnS,hnk⟩:=mem_filter.mp hn
    have hnI:n∈Icc 2 k:=mem_Icc.mpr ⟨hS n hnS,hnk⟩
    by_cases ha:n∈availableModuli k
    · exact mem_union_left _ ha
    · have hb : n∈(largePrimes k).biUnion (largeMultiples k) := by
        rwa [availableModuli_sdiff,mem_sdiff,not_and_or,not_not,or_iff_right (not_not.mpr hnI)] at ha
      obtain ⟨p,hp,hpn⟩:=mem_biUnion.mp hb
      have hpp: p.Prime:=(mem_filter.mp hp).2.1
      have hd: p∣n := ((mem_largeMultiples hpp.pos).mp hpn).2.2
      have hpP:p∈P := mem_inter.mpr ⟨hp,hpp.mem_primeFactors (hd.trans (modulus_dvd_period hnS)) (period_pos hS).ne'⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,hpP,hpn⟩)
  have hdis : Disjoint (availableModuli k) (P.biUnion (largeMultiples k)) := by
    apply disjoint_left.mpr
    intro n hn ht
    obtain ⟨p,hp,hpn⟩:=mem_biUnion.mp ht
    have hlarge:p∈largePrimes k:=(mem_inter.mp hp).1
    rw [availableModuli_sdiff,mem_sdiff] at hn
    exact hn.2 (mem_biUnion.mpr ⟨p,hlarge,hpn⟩)
  have hPdis:(↑P:Set ℕ).PairwiseDisjoint (largeMultiples k) := by
    intro p hp q hq hn
    exact largeMultiples_pairwiseDisjoint k (mem_inter.mp hp).1
      (mem_inter.mp hq).1 hn
  have hUnion : reciprocalMass (availableModuli k ∪ P.biUnion (largeMultiples k)) =
      reciprocalMass (availableModuli k)+∑ p∈P,cutoffHarmonic (k/p)/(p:ℝ) := by
    unfold reciprocalMass
    rw [sum_union hdis,sum_biUnion hPdis]
    congr 1
    apply sum_congr rfl
    intro p hp
    exact largeMultiples_mass ((mem_filter.mp (mem_inter.mp hp).1).2.1.pos)
  have hharm (p:ℕ) : cutoffHarmonic (k/p)≤cutoffHarmonic k := by
    unfold cutoffHarmonic
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans (Nat.div_le_self _ _)⟩
    · intro j hj hj'
      positivity
  have hRemoved :
      (∑ p∈P,cutoffHarmonic (k/p)/(p:ℝ))≤cutoffHarmonic k*(∑ p∈P,(p:ℝ)⁻¹) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro p hp
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right (hharm p) (by positivity : 0≤(p:ℝ)⁻¹)
  have hhi:reciprocalMass (S.filter (fun n=>¬n≤k))≤1 := by
    unfold reciprocalMass
    calc
      _ ≤ ∑ n ∈ S.filter (fun n=>¬n≤k), (1:ℝ)/(k:ℝ) := by
        apply sum_le_sum
        intro n hn
        have hkn:k<n:=lt_of_not_ge (mem_filter.mp hn).2
        exact one_div_le_one_div_of_le hk0 (by exact_mod_cast hkn.le)
      _ = ((S.filter (fun n=>¬n≤k)).card:ℝ)*((1:ℝ)/(k:ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (k:ℝ)*((1:ℝ)/(k:ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_filter_le S (fun n=>¬n≤k)
      _ = 1 := by field_simp
  have hfull : reciprocalMass (S.filter (fun n=>n≤k))+
      reciprocalMass (S.filter (fun n=>¬n≤k))=reciprocalMass S := by
    unfold reciprocalMass
    exact sum_filter_add_sum_filter_not S (fun n=>n≤k) _
  have hlow' := (reciprocalMass_mono hlow).trans_eq hUnion
  change _≤reciprocalMass (availableModuli k)+1+cutoffHarmonic k*(∑ p∈P,(p:ℝ)⁻¹)
  linarith

/-- Simpson controls the actual reciprocal tail of the primes beyond
sqrt(k log k). Each such p pays at least half p² ≥ k log k in the
comparison between reciprocal weight and its first digit cost. -/
theorem periodWindow_large_mass (S:Finset ℕ) (hI:Irreducible S)
    (hk:0<Real.log (S.card:ℝ)) :
    (∑ p∈(periodWindow S S.card).filter
       (fun p:ℕ=>(S.card:ℝ)*Real.log (S.card:ℝ)<(p:ℝ)^2),(p:ℝ)⁻¹)
       ≤2/Real.log (S.card:ℝ) := by
  classical
  let k:=S.card
  let Q:=(periodWindow S k).filter (fun p:ℕ=>(k:ℝ)*Real.log (k:ℝ)<(p:ℝ)^2)
  have hk0:0<(k:ℝ):=by
    have hkNat : k≠0 := by
      intro hzero
      change 0<Real.log (k:ℝ) at hk
      simp [hzero] at hk
    exact_mod_cast Nat.pos_of_ne_zero hkNat
  have hd:0<(k:ℝ)*Real.log (k:ℝ):=mul_pos hk0 hk
  have hbudget:∑ p∈Q,(p-1:ℕ)≤k := by
    have hsum := periodWindow_cost S hI.1.1
    have hcut : ∑ p∈Q,(p-1:ℕ)≤∑ p∈periodWindow S k,(p-1:ℕ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;omega)
    have hsim:=irreducible_primePowerCost S hI
    have hsim' : primePowerCost (commonPeriod S)≤k := by
      change 1+primePowerCost (commonPeriod S)≤k at hsim
      omega
    exact hcut.trans (hsum.trans hsim')
  change (∑ p∈Q,(p:ℝ)⁻¹)≤2/Real.log (k:ℝ)
  calc
    _ ≤ ∑ p∈Q, (2/((k:ℝ)*Real.log (k:ℝ)))*((p-1:ℕ):ℝ) := by
      apply sum_le_sum
      intro p hp
      have hh:=mem_filter.mp hp
      have hP:=mem_inter.mp hh.1
      have hpp: p.Prime:=(mem_filter.mp hP.1).2.1
      have hp0:0<(p:ℝ):=by exact_mod_cast hpp.pos
      have hp2:2≤(p:ℝ):=by exact_mod_cast hpp.two_le
      have hc:((p-1:ℕ):ℝ)=(p:ℝ)-1 := by rw [Nat.cast_sub hpp.one_le];norm_num
      rw [div_mul_eq_mul_div,←one_div]
      apply (div_le_div_iff₀ hp0 hd).mpr
      rw [hc]
      nlinarith [hh.2,mul_nonneg hp0.le (sub_nonneg.mpr hp2)]
    _ = (2/((k:ℝ)*Real.log (k:ℝ)))*(∑ p∈Q,((p-1:ℕ):ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (2/((k:ℝ)*Real.log (k:ℝ)))*(k:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hbudget
    _ = _ := by field_simp

end Erdos1189
