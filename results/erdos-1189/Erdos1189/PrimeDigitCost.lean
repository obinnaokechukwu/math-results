module
public import Erdos1189.PrimeDigitModel
public import Erdos1189.PrimePowerCost
public import Mathlib.Data.Fintype.Sets
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- Counting the actual coordinate roster recovers Simpson's cost:
there is one p-1 contribution for every prime-power digit. -/
theorem digitCost_univ (N:ℕ) :
    digitCost (digitAlphabet N) (Finset.univ:Finset (Digit N))=primePowerCost N := by
  classical
  unfold digitCost primePowerCost
  rw [Finset.univ_eq_attach (digitLocations N)]
  change (∑ i∈(digitLocations N).attach, (i.val.1-1))=
    ∑ p∈N.factorization.support,N.factorization p*(p-1)
  rw [Finset.sum_attach (digitLocations N) (fun i:ℕ×ℕ=>i.1-1)]
  have hD:Set.PairwiseDisjoint (↑N.primeFactors:Set ℕ)
      (fun p=>(Finset.Icc 1 (N.factorization p)).image (fun j=>(p,j))) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro q hqa hqb
    obtain ⟨j,_,hja⟩:=Finset.mem_image.mp hqa
    obtain ⟨k,_,hkb⟩:=Finset.mem_image.mp hqb
    exact hab ((congrArg Prod.fst hja).trans (congrArg Prod.fst hkb).symm)
  unfold digitLocations
  rw [Finset.sum_biUnion hD,Nat.support_factorization]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_image (fun a _ b _ h=>congrArg Prod.snd h)]
  simp only [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  rfl

/-- Every nontrivial prime power dividing the common period already
divides at least one actual modulus of the finite family. -/
theorem primePow_dvd_period_find (S:Finset ℕ) (hS:ValidModuli S)
    {p j:ℕ} (hp:p.Prime) (hj:0<j) (hd:p^j∣commonPeriod S) :
    ∃ n∈S,p^j∣n := by
  classical
  induction S using Finset.induction_on with
  | empty=>
    have hOne:p^j∣(1:ℕ):=by simpa only [commonPeriod,Finset.lcm_empty] using hd
    have hle:= (hp.pow_dvd_iff_le_factorization (by decide:1≠0)).mp hOne
    rw [Nat.factorization_one] at hle
    change j≤0 at hle
    omega
  | @insert n T hnt ih=>
    have hnt':n≠0:=by have h:=hS n (Finset.mem_insert_self _ _);omega
    have hT:ValidModuli T:=validModuli_subset (Finset.subset_insert _ _) hS
    have hP:(commonPeriod T)≠0:=ne_of_gt (period_pos hT)
    have hD:p^j∣n.lcm (commonPeriod T):=by
      simpa only [commonPeriod,Finset.lcm_insert,lcm_eq_nat_lcm,id_eq] using hd
    have hLe:= (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hnt' hP)).mp hD
    rw [Nat.factorization_lcm hnt' hP,Finsupp.sup_apply] at hLe
    by_cases hn:j≤n.factorization p
    · exact ⟨n,Finset.mem_insert_self _ _,(hp.pow_dvd_iff_le_factorization hnt').mpr hn⟩
    · have hPt:j≤(commonPeriod T).factorization p:=by omega
      obtain ⟨m,hm,hpm⟩:=ih hT ((hp.pow_dvd_iff_le_factorization hP).mpr hPt)
      exact ⟨m,Finset.mem_insert_of_mem hm,hpm⟩

/-- For the genuine least common multiple every coordinate is used by
the actual original moduli, not by an enlarged abstract row family. -/
theorem usedDigits_commonPeriod (S:Finset ℕ) (hS:ValidModuli S) :
    usedDigits (modulusSupport (commonPeriod S)) S=(Finset.univ:Finset (Digit (commonPeriod S))) := by
  ext i
  rw [mem_usedDigits]
  constructor
  · intro _
    exact Finset.mem_univ _
  · intro _
    have hP:(commonPeriod S)≠0:=ne_of_gt (period_pos hS)
    have hD:digitAlphabet (commonPeriod S) i ^ digitLevel (commonPeriod S) i∣commonPeriod S:=
      ((digit_prime (commonPeriod S) i).pow_dvd_iff_le_factorization hP).mpr
        (digitLevel_le (commonPeriod S) i)
    obtain ⟨n,hn,hpn⟩:=primePow_dvd_period_find S hS (digit_prime (commonPeriod S) i)
      (digitLevel_pos (commonPeriod S) i) hD
    exact ⟨n,hn,(mem_modulusSupport (commonPeriod S) n i).mpr hpn⟩

theorem used_digitCost_commonPeriod (S:Finset ℕ) (hS:ValidModuli S) :
    digitCost (digitAlphabet (commonPeriod S)) (usedDigits (modulusSupport (commonPeriod S)) S)=
      primePowerCost (commonPeriod S) := by
  rw [usedDigits_commonPeriod S hS,digitCost_univ]

end Erdos1189
