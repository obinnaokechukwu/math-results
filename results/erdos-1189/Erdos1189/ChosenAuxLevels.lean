module
public import Erdos1189.ConcreteAuxiliaryExtension
public import Mathlib.Data.Finset.Max
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- Base levels, the selected binary prefix, selected odd extra
digits, and first levels of all remaining primes. -/
def chosenAuxLevels (Y b:ℕ) (A:Finset ℕ) (p:ℕ) : ℕ :=
  if p∈Nat.primesLE Y then
    (basePeriod Y).factorization p+(if p=2 then b else if p∈A then 1 else 0)
  else 1

theorem chosenAuxLevels_base (Y b:ℕ) (A:Finset ℕ) (p:ℕ)
    (hp:p∈Nat.primesLE Y) :
    (basePeriod Y).factorization p≤chosenAuxLevels Y b A p := by
  unfold chosenAuxLevels
  rw [ite_eq_left hp]
  omega

theorem chosenAuxLevels_new (Y b:ℕ) (A:Finset ℕ) (p:ℕ)
    (hp:p∉Nat.primesLE Y) : chosenAuxLevels Y b A p=1 := ite_eq_right hp

/-- Exact base plus optional digit charge: a binary level costs one,
each selected small odd extra costs p−1, and each new optional
prime also costs p−1. -/
theorem chosenAuxLevels_cost (Y b:ℕ) (A O:Finset ℕ)
    (hY:2≤Y) (hA:A⊆(Nat.primesLE Y).erase 2)
    (hO:∀ p∈O,Y<p) :
    (∑ p∈concreteAuxPrimes Y O,chosenAuxLevels Y b A p*(p-1)) =
      primePowerCost (basePeriod Y)+b+
        (∑ p∈A,(p-1))+(∑ p∈O,(p-1)) := by
  classical
  let P:=Nat.primesLE Y
  have hPO:Disjoint P O:=by
    apply Finset.disjoint_left.mpr
    intro p hp hpo
    exact (not_le_of_gt (hO p hpo)) (Nat.mem_primesLE.mp hp).1
  have h2:2∈P:=Nat.mem_primesLE.mpr ⟨hY,Nat.prime_two⟩
  have hPA:A⊆P:=hA.trans (Finset.erase_subset _ _)
  have h2A:2∉A:=fun he=>(Finset.mem_erase.mp (hA he)).1 rfl
  have hBase:(basePeriod Y).primeFactors=P:=by
    ext p
    rw [basePeriod_primeFactor_iff,Nat.mem_primesLE,and_comm]
  have heBase:primePowerCost (basePeriod Y)=∑ p∈P,(basePeriod Y).factorization p*(p-1):=by
    rw [primePowerCost,Nat.support_factorization,hBase]
  have hExtra:(∑ p∈P,(if p=2 then b else if p∈A then 1 else 0)*(p-1))=
      b+∑ p∈A,(p-1):=by
    have hrow (p:ℕ) : (if p=2 then b else if p∈A then 1 else 0)*(p-1)=
        (if p=2 then b else 0)+(if p∈A then p-1 else 0):=by
      by_cases hp:p=2
      · subst p; simp [h2A]
      · by_cases h:p∈A <;> simp [hp,h]
    simp_rw [hrow]
    rw [Finset.sum_add_distrib]
    have hB:(∑ p∈P,if p=2 then b else 0)=b:=by
      rw [Finset.sum_eq_single 2]
      · simp
      · intro p _ hp
        simp [hp]
      · exact fun h=>False.elim (h h2)
    rw [hB,←Finset.sum_filter]
    congr 1
    have he:P.filter (fun p=>p∈A)=A:=by
      ext p
      exact ⟨fun hp=>(Finset.mem_filter.mp hp).2,fun hp=>Finset.mem_filter.mpr ⟨hPA hp,hp⟩⟩
    rw [he]
  unfold concreteAuxPrimes
  change (∑ p∈P∪O,chosenAuxLevels Y b A p*(p-1))=_
  rw [Finset.sum_union hPO]
  have heO:(∑ p∈O,chosenAuxLevels Y b A p*(p-1))=∑ p∈O,(p-1):=by
    apply Finset.sum_congr rfl
    intro p hp
    rw [chosenAuxLevels_new Y b A p (fun h=>Finset.disjoint_left.mp hPO h hp),one_mul]
  rw [heO,heBase]
  congr 1
  have heP:(∑ p∈P,chosenAuxLevels Y b A p*(p-1))=
      ∑ p∈P,((basePeriod Y).factorization p+(if p=2 then b else if p∈A then 1 else 0))*(p-1):=by
    apply Finset.sum_congr rfl
    intro p hp
    unfold chosenAuxLevels
    rw [ite_eq_left hp]
  rw [heP]
  simp_rw [Nat.add_mul,Finset.sum_add_distrib,hExtra]
  omega

/-- Root multipliers that must be used: the maximal full power
of every small prime, and the last selected optional prime. -/
noncomputable def requiredRootMultipliers (Y:ℕ) (O:Finset ℕ) (E:ℕ→ℕ) : Finset ℕ :=
  ((Nat.primesLE Y).image (fun p=>p^E p))∪
    (if h:O.Nonempty then {O.max' h} else ∅)

theorem requiredRoot_base (Y:ℕ) (O:Finset ℕ) (E:ℕ→ℕ) {p:ℕ}
    (hp:p∈Nat.primesLE Y) : p^E p∈requiredRootMultipliers Y O E :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)

theorem requiredRoot_last (Y:ℕ) (O:Finset ℕ) (E:ℕ→ℕ) {p:ℕ}
    (hp:p∈O) (hMax:∀ q∈O,q≤p) : p∈requiredRootMultipliers Y O E := by
  classical
  let h:O.Nonempty:=⟨p,hp⟩
  have he:O.max' h=p:=le_antisymm (hMax _ (Finset.max'_mem _ h)) (Finset.le_max' _ _ hp)
  unfold requiredRootMultipliers
  exact Finset.mem_union_right _ (by rw [dite_eq_left h,he];simp)

theorem requiredRoot_card_le (Y:ℕ) (O:Finset ℕ) (E:ℕ→ℕ) :
    (requiredRootMultipliers Y O E).card≤(Nat.primesLE Y).card+1 := by
  classical
  unfold requiredRootMultipliers
  have h:=Finset.card_union_le ((Nat.primesLE Y).image (fun p=>p^E p))
    (if h:O.Nonempty then {O.max' h} else ∅)
  have h1:((Nat.primesLE Y).image (fun p=>p^E p)).card≤(Nat.primesLE Y).card:=
    Finset.card_image_le
  have h2:(if h:O.Nonempty then {O.max' h} else (∅:Finset ℕ)).card≤1:=by
    split <;> simp
  omega

/-- Choose the distinct root multipliers while mandating all
inspection powers and the predecessor-chain endpoint. -/
theorem choose_root_multipliers (Y X k:ℕ) (O:Finset ℕ) (E:ℕ→ℕ)
    (hk:(requiredRootMultipliers Y O E).card≤k)
    (hSupply:k≤(boundedBaseDivisors Y X).card) :
    ∃ R:Finset ℕ,R.card=k ∧ requiredRootMultipliers Y O E⊆R ∧
      R⊆boundedBaseDivisors Y X∪requiredRootMultipliers Y O E := by
  obtain ⟨R,h1,h2,h3⟩:=extend_mandatory_multipliers
    (boundedBaseDivisors Y X∪requiredRootMultipliers Y O E)
    (requiredRootMultipliers Y O E) k Finset.subset_union_right hk
    (hSupply.trans (Finset.card_le_card Finset.subset_union_left))
  exact ⟨R,h3,h1,h2⟩

end Erdos1189
