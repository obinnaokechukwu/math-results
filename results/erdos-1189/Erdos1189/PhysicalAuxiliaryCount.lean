module
public import Erdos1189.PhysicalAuxExtension
public import Erdos1189.PrimeDigitCost

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- Exact cardinal of the literal augmented labelled family. Every
ending block is counted once; no terminal row overlaps one. -/
theorem AuxiliaryExtension.card_enlarged {ι ρ:Type*} [DecidableEq ι] [DecidableEq ρ]
    {p:ι→ℕ} {support:ρ→Finset ι} {m:ℕ}
    (E:AuxiliaryExtension p support m) :
    E.enlarged.card=E.terminal.card+∑ j:Fin m,(p (E.digit j)-1) := by
  classical
  have hdisj:Disjoint E.terminal (Finset.univ.biUnion E.rows):=by
    apply Finset.disjoint_left.mpr
    intro r hr h
    obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp (E.disjoint_terminal j) hr hj
  have hPair:Set.PairwiseDisjoint (↑(Finset.univ:Finset (Fin m)):Set (Fin m)) E.rows:=by
    intro j _ k _ hne
    apply Finset.disjoint_left.mpr
    intro r hj hk
    exact hne (E.toAuxiliarySchedule.row_group_unique hj hk)
  unfold AuxiliaryExtension.enlarged
  rw [Finset.card_union_of_disjoint hdisj,Finset.card_biUnion hPair]
  congr 1
  exact Finset.sum_congr rfl (fun j _=>E.card_rows j)

/-- Count a restricted literal prime-digit roster by full prime
levels. This is the exact auxiliary row overhead, not just an
upper bound. -/
theorem auxiliary_digitCost_by_prime (N:ℕ) (S:Finset ℕ) :
    digitCost (digitAlphabet N) (Finset.univ.filter (fun i:Digit N=>digitAlphabet N i∈S)) =
      ∑ p∈N.primeFactors.filter (fun p=>p∈S),N.factorization p*(p-1) := by
  classical
  unfold digitCost
  rw [Finset.sum_filter,Finset.univ_eq_attach]
  change (∑ i∈(digitLocations N).attach,(if i.val.1∈S then i.val.1-1 else 0))=_
  rw [Finset.sum_attach (digitLocations N) (fun q:ℕ×ℕ=>if q.1∈S then q.1-1 else 0)]
  have hD:Set.PairwiseDisjoint (↑N.primeFactors:Set ℕ)
      (fun p=>(Finset.Icc 1 (N.factorization p)).image (fun j=>(p,j))) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro q hqa hqb
    obtain ⟨j,_,hja⟩:=Finset.mem_image.mp hqa
    obtain ⟨k,_,hkb⟩:=Finset.mem_image.mp hqb
    exact hab ((congrArg Prod.fst hja).trans (congrArg Prod.fst hkb).symm)
  unfold digitLocations
  rw [Finset.sum_biUnion hD,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_image (fun a _ b _ h=>congrArg Prod.snd h)]
  by_cases h:p∈S
  · simp only [h,ite_true,Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    rfl
  · simp [h]

theorem physical_aux_digit_sum (N m:ℕ) (S:Finset ℕ) (e:Fin m↪Digit N)
    (hS:∀ j,digitAlphabet N (e j)∈S)
    (hAll:∀ i:Digit N,digitAlphabet N i∈S→∃ j,e j=i) :
    (∑ j:Fin m,(digitAlphabet N (e j)-1))=
      ∑ p∈N.primeFactors.filter (fun p=>p∈S),N.factorization p*(p-1) := by
  classical
  have he:(Finset.univ:Finset (Fin m)).map e=
      (Finset.univ:Finset (Digit N)).filter (fun i=>digitAlphabet N i∈S):=by
    ext i
    constructor
    · intro hi
      obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS j⟩
    · intro hi
      obtain ⟨j,hj⟩:=hAll i (Finset.mem_filter.mp hi).2
      exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩
  rw [←Finset.sum_map (Finset.univ:Finset (Fin m)) e (fun i=>digitAlphabet N i-1),he]
  exact auxiliary_digitCost_by_prime N S

end Erdos1189
