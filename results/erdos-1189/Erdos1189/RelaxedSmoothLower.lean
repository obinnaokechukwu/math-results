module
public import Erdos1189.FirstDivisorsCutoff
public import Erdos1189.CutoffPrimeCost
public import Erdos1189.SmoothCutoffMass
public import Erdos1189.FixedSizeTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- First unavailable power of an actual prime in the cutoff lcm. -/
def firstMissingPower (X p : ℕ) : ℕ := p^((cutoffPeriod X).factorization p+1)

theorem firstMissingPower_gt (X p : ℕ) (hp:p.Prime) : X<firstMissingPower X p := by
  by_contra h
  have hle : firstMissingPower X p≤X:=le_of_not_gt h
  have hdiv := (cutoffPeriod_primePow_dvd_iff hp (Nat.succ_pos _)).mpr hle
  have hd := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (cutoffPeriod_pos X))).mp hdiv
  exact (Nat.not_succ_le_self _) hd

/-- Every smooth integer missing from the cutoff lcm has a first missing
prime power dividing it, at a prime in the actual smooth prime roster. -/
theorem missing_smooth_power {k X n : ℕ}
    (hn : n∈smoothCutoffModuli k (X:ℝ)) (hnot : ¬n∣cutoffPeriod X) :
    ∃ p∈Nat.primesLE X,firstMissingPower X p∣n := by
  classical
  have hn' : n∈Icc 2 k ∧ ∀ p∈n.primeFactors,(p:ℝ)≤(X:ℝ) := Finset.mem_filter.mp hn
  have hn0:n≠0:=by have h:= (Finset.mem_Icc.mp hn'.1).1;omega
  have hnL : ¬ n.factorization≤(cutoffPeriod X).factorization := by
    intro h
    exact hnot ((Nat.factorization_le_iff_dvd hn0 (Nat.ne_of_gt (cutoffPeriod_pos X))).mp h)
  rw [Finsupp.le_def] at hnL
  push Not at hnL
  obtain ⟨p,hp⟩:=hnL
  have hpn : p∈n.primeFactors:=by
    rw [←Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  have hpp:=Nat.prime_of_mem_primeFactors hpn
  refine ⟨p,Nat.mem_primesLE.mpr ⟨by exact_mod_cast hn'.2 p hpn,hpp⟩,?_⟩
  exact (hpp.pow_dvd_iff_le_factorization hn0).mpr hp

theorem reciprocalMass_union_le (A B:Finset ℕ) :
    reciprocalMass (A∪B)≤reciprocalMass A+reciprocalMass B := by
  have h : reciprocalMass (A∪B)=reciprocalMass (A\B)+reciprocalMass B := by
    unfold reciprocalMass
    rw [←Finset.sdiff_union_self_eq_union,Finset.sum_union Finset.sdiff_disjoint]
  rw [h]
  exact add_le_add_left (reciprocalMass_mono Finset.sdiff_subset) _

theorem reciprocalMass_biUnion_le (P:Finset ℕ) (B:ℕ→Finset ℕ) :
    reciprocalMass (P.biUnion B)≤∑ p∈P,reciprocalMass (B p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [reciprocalMass]
  | @insert p P hp ih=>
      rw [Finset.biUnion_insert,Finset.sum_insert hp]
      exact (reciprocalMass_union_le _ _).trans (add_le_add_right ih _)

/-- The missed smooth reciprocal mass is charged only once per prime at its
first missing power. Repeated hits may only enlarge this upper bound. -/
theorem missing_smooth_mass (k X N : ℕ) (hX:0<X) (hN:N≠0) (hd:cutoffPeriod X∣N) :
    reciprocalMass (smoothCutoffModuli k (X:ℝ) \ nontrivialDivisors N)≤
      cutoffHarmonic k*((Nat.primesLE X).card:ℝ)/(X:ℝ) := by
  classical
  let A:=smoothCutoffModuli k (X:ℝ) \ nontrivialDivisors N
  let P:=Nat.primesLE X
  let B:=P.biUnion (fun p=>largeMultiples k (firstMissingPower X p))
  have hs:A⊆B:=by
    intro n hn
    obtain ⟨hna,hnb⟩:=mem_sdiff.mp hn
    have hna' : n∈Icc 2 k ∧ ∀ p∈n.primeFactors,(p:ℝ)≤(X:ℝ) := mem_filter.mp hna
    have hn2 := (mem_Icc.mp hna'.1).1
    have hnot : ¬n∣cutoffPeriod X:=fun h=>hnb (mem_nontrivialDivisors.mpr ⟨hn2,h.trans hd,hN⟩)
    obtain ⟨p,hP,hpD⟩:=missing_smooth_power hna hnot
    have hp:=Nat.prime_of_mem_primesLE hP
    have hfpos:0<firstMissingPower X p:=(Nat.zero_le X).trans_lt (firstMissingPower_gt X p hp)
    exact mem_biUnion.mpr ⟨p,hP,(mem_largeMultiples hfpos).mpr ⟨by omega,(mem_Icc.mp hna'.1).2,hpD⟩⟩
  have hMass : reciprocalMass B≤∑ p∈P,reciprocalMass (largeMultiples k (firstMissingPower X p)) := by
    exact reciprocalMass_biUnion_le P (fun p=>largeMultiples k (firstMissingPower X p))
  have hBound : (∑ p∈P,reciprocalMass (largeMultiples k (firstMissingPower X p)))≤
      ∑ _p∈P,cutoffHarmonic k/(X:ℝ) := by
    apply sum_le_sum
    intro p hp
    have hpp:=Nat.prime_of_mem_primesLE hp
    have hgt:=firstMissingPower_gt X p hpp
    have hfpos:0<firstMissingPower X p:=hX.trans hgt
    have hH : cutoffHarmonic (k/firstMissingPower X p)≤cutoffHarmonic k := by
      unfold cutoffHarmonic
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans (Nat.div_le_self _ _)⟩
      · intro n _ _; positivity
    rw [largeMultiples_mass hfpos]
    calc
      _≤cutoffHarmonic k/(firstMissingPower X p:ℝ):=div_le_div_of_nonneg_right hH (by positivity)
      _≤_:=div_le_div_of_nonneg_left (by unfold cutoffHarmonic;positivity) (by exact_mod_cast hX) (by exact_mod_cast hgt.le)
  calc
    reciprocalMass A≤reciprocalMass B:=reciprocalMass_mono hs
    _≤_:=hMass
    _≤_:=hBound
    _=cutoffHarmonic k*((Nat.primesLE X).card:ℝ)/(X:ℝ):=by
      simp only [sum_const,nsmul_eq_mul]
      ring

/-- The exact lower bound on the relaxed maximum using all present smooth
integers through k. N is any actual candidate of exact cost containing the
cutoff lcm. -/
theorem relaxed_smooth_lower (k X N : ℕ) (hX:0<X)
    (hN:N∈relaxedPeriods k) (hd:cutoffPeriod X∣N) :
    reciprocalMass (smoothCutoffModuli k (X:ℝ))≤(relaxedDivisorValue k:ℝ)+
      cutoffHarmonic k*((Nat.primesLE X).card:ℝ)/(X:ℝ) := by
  classical
  let A:=smoothCutoffModuli k (X:ℝ)
  let T:=A∩nontrivialDivisors N
  have hN':=mem_relaxedPeriods.mp hN
  have hsub:T⊆firstDivisors N k := by
    intro n hn
    obtain ⟨hna,hnD⟩:=mem_inter.mp hn
    have hnI : n∈Icc 2 k := (mem_filter.mp hna).1
    exact mem_firstDivisors_of_le hN'.2.2 hnD (mem_Icc.mp hnI).2
  have hW : reciprocalMass T≤(relaxedDivisorValue k:ℝ) := by
    apply (reciprocalMass_mono hsub).trans
    rw [reciprocalMass_eq_weight]
    exact_mod_cast relaxed_candidate_le hN
  have hMiss := missing_smooth_mass k X N hX hN'.1 hd
  have hSum : reciprocalMass (A \ nontrivialDivisors N)+reciprocalMass T=reciprocalMass A := by
    unfold reciprocalMass T
    rw [←Finset.sum_union (Finset.disjoint_sdiff_inter A (nontrivialDivisors N)),Finset.sdiff_union_inter]
  change reciprocalMass (A \ nontrivialDivisors N)≤_ at hMiss
  change reciprocalMass A≤_
  linarith

end Erdos1189
