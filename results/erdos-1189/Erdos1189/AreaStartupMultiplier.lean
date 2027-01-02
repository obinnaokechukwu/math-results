module
public import Erdos1189.AreaPrefixPrimeLevel
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset

theorem areaStartupGreedy_primes {U:Finset AreaSegment} (i:Fin U.card) :
    5≤areaPrefixPrimes U i:=(areaPrefixOrder U i).val.property.2.1

theorem primeOrderPrimes_concat {m n:ℕ} (p:Fin m→ℕ) (q:Fin n→ℕ) :
    primeOrderPrimes (primeConcat p q)=primeOrderPrimes p∪primeOrderPrimes q := by
  ext a
  simp only [primeOrderPrimes,mem_image,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.addCases (fun j=>?_ ) (fun j=>?_ ) i
    · exact Or.inl ⟨j,by simp [primeConcat]⟩
    · exact Or.inr ⟨j,by simp [primeConcat]⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨Fin.castAdd n i,by simp [primeConcat]⟩
    · exact ⟨Fin.natAdd m i,by simp [primeConcat]⟩

theorem areaStartupPrimeRoster {b r:ℕ} (hb:0<b) (U:Finset AreaSegment) :
    primeOrderPrimes (areaStartupSequence b U r)={2,3}∪primeOrderPrimes (areaPrefixPrimes U) := by
  classical
  unfold areaStartupSequence
  simp_rw [primeOrderPrimes_concat]
  ext a
  simp only [primeOrderPrimes,mem_image,mem_univ,true_and,mem_union,mem_insert,mem_singleton]
  constructor
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩|h|⟨i,rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr h
    · exact Or.inl (Or.inl rfl)
  · rintro ((rfl|rfl)|h)
    · exact Or.inl ⟨⟨0,hb⟩,rfl⟩
    · exact Or.inr (Or.inl ⟨⟨0,hb⟩,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))

theorem areaPrefixPrimes_excludes (U:Finset AreaSegment) (p:ℕ) (hp:p<5) :
    p∉primeOrderPrimes (areaPrefixPrimes U) := by
  intro h
  obtain ⟨i,_,he⟩:=mem_image.mp h
  have hh:=areaStartupGreedy_primes i
  omega

theorem areaStartupGreedy_multiplier_log {b r:ℕ} (hb:0<b) (U:Finset AreaSegment) (q:AreaSegment)
    (hU:∀ a,a∈U↔areaKey a<areaKey q) (i:Fin U.card) :
    Real.log ((primeOrderMultiplier (areaStartupSequence b U r) (areaStartupGreedyIndex i)).divisors.card:ℝ)=
      2*Real.log ((b:ℝ)+1)+areaPrefixGain U i.val-
        Real.log (((areaPrefixOrder U i).val.val.2:ℕ):ℝ) := by
  let p:=areaStartupSequence b U r
  let j:=areaStartupGreedyIndex (b:=b) (r:=r) i
  have hp:=areaStartupSequence_prime b U r
  have hQ:primeOrderCount p j.val (p j)+1=(areaPrefixOrder U i).val.val.2:=by
    unfold p j
    rw [areaStartupGreedy_prime,areaStartupGreedy_count]
    have h5:=areaStartupGreedy_primes i
    have h2:2≠areaPrefixPrimes U i:=by omega
    have h3:3≠areaPrefixPrimes U i:=by omega
    rw [ite_eq_right h2,ite_eq_right h3,zero_add,zero_add,areaPrefixPrimes_level U q hU i]
  have h2:2∉primeOrderPrimes (areaPrefixPrimes U):=areaPrefixPrimes_excludes U 2 (by decide)
  have h3:3∉primeOrderPrimes (areaPrefixPrimes U):=areaPrefixPrimes_excludes U 3 (by decide)
  have hdis:Disjoint ({2,3}:Finset ℕ) (primeOrderPrimes (areaPrefixPrimes U)):=by
    apply disjoint_left.mpr
    intro a ha hh
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> contradiction
  have hProd:Real.log ((primeOrderProduct p j.val).divisors.card:ℝ)=
      2*Real.log ((b:ℝ)+1)+areaPrefixGain U i.val := by
    rw [primeOrderProduct_log_card p hp,show primeOrderPrimes p={2,3}∪primeOrderPrimes (areaPrefixPrimes U) from areaStartupPrimeRoster hb U,
      sum_union hdis]
    have hcount2:primeOrderCount p j.val 2=b:=by
      unfold p j
      rw [areaStartupGreedy_count,primeOrderCount_eq_zero_of_not_prime _ _ _ h2]
      simp
    have hcount3:primeOrderCount p j.val 3=b:=by
      unfold p j
      rw [areaStartupGreedy_count,primeOrderCount_eq_zero_of_not_prime _ _ _ h3]
      simp
    rw [sum_insert (by decide: (2:ℕ)∉({3}:Finset ℕ)),sum_singleton,hcount2,hcount3]
    have hEq:(∑ a∈primeOrderPrimes (areaPrefixPrimes U),Real.log ((primeOrderCount p j.val a:ℝ)+1))=
        ∑ a∈primeOrderPrimes (areaPrefixPrimes U),Real.log ((primeOrderCount (areaPrefixPrimes U) i.val a:ℝ)+1) := by
      apply sum_congr rfl
      intro a ha
      obtain ⟨x,_,hx⟩:=mem_image.mp ha
      have h5:=areaStartupGreedy_primes x
      have h2':2≠a:=by omega
      have h3':3≠a:=by omega
      unfold p j
      rw [areaStartupGreedy_count,ite_eq_right h2',ite_eq_right h3',zero_add,zero_add]
    rw [hEq,←primeOrderProduct_log_card (areaPrefixPrimes U) (fun i=>(areaPrefixOrder U i).val.property.1),
      areaPrefixGain_divisors U q hU i.val i.isLt.le]
    ring
  change Real.log ((primeOrderMultiplier p j).divisors.card:ℝ)=_
  rw [primeOrderMultiplier_log_card p hp j,hProd]
  have hh:(primeOrderCount p j.val (p j):ℝ)+1=( (areaPrefixOrder U i).val.val.2:ℝ):=by exact_mod_cast hQ
  rw [hh]

/-- The two independent small-prime multipliers really produce
(b+1)² different divisors of every greedy multiplier product. -/
theorem areaStartupGreedy_multiplier_card {b r:ℕ} (hb:0<b) (U:Finset AreaSegment) (i:Fin U.card) :
    (b+1)^2≤(primeOrderMultiplier (areaStartupSequence b U r) (areaStartupGreedyIndex i)).divisors.card := by
  let p:=areaStartupSequence b U r
  let j:=areaStartupGreedyIndex (b:=b) (r:=r) i
  let M:=primeOrderMultiplier p j
  have hp:=areaStartupSequence_prime b U r
  have hM:0<M:=primeOrderMultiplier_pos p hp j
  have h5:5≤p j:=by unfold p j;rw [areaStartupGreedy_prime];exact areaStartupGreedy_primes i
  have h2:2∉primeOrderPrimes (areaPrefixPrimes U):=areaPrefixPrimes_excludes U 2 (by decide)
  have h3:3∉primeOrderPrimes (areaPrefixPrimes U):=areaPrefixPrimes_excludes U 3 (by decide)
  have hF2:M.factorization 2=b:=by
    unfold M p j
    rw [primeOrderMultiplier_factorization _ hp,ite_eq_right (by omega : 2≠p j),
      areaStartupGreedy_count,primeOrderCount_eq_zero_of_not_prime _ _ _ h2]
    simp
  have hF3:M.factorization 3=b:=by
    unfold M p j
    rw [primeOrderMultiplier_factorization _ hp,ite_eq_right (by omega : 3≠p j),
      areaStartupGreedy_count,primeOrderCount_eq_zero_of_not_prime _ _ _ h3]
    simp
  have hsub:({2,3}:Finset ℕ)⊆M.primeFactors:=by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    change a∈M.factorization.support
    apply Finsupp.mem_support_iff.mpr
    rcases ha with rfl|rfl
    · rw [hF2];omega
    · rw [hF3];omega
  change _≤M.divisors.card
  rw [Nat.card_divisors hM.ne']
  calc
    _ = ∏ a∈({2,3}:Finset ℕ),(M.factorization a+1) := by
      rw [prod_insert (by decide),prod_singleton,hF2,hF3,pow_two]
    _ ≤ _ := prod_le_prod_of_subset_of_one_le hsub (fun a _ _=>Nat.succ_le_succ (Nat.zero_le (M.factorization a)))

end Erdos1189
