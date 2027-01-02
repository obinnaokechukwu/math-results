module
public import Erdos1189.ConcreteAuxiliaryRows
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

variable {Y X:ℕ} {O C:Finset ℕ} {E:ℕ→ℕ}

def ConcreteEndingData.augmented (D:ConcreteEndingData Y X O C E) (T:Finset ℕ) : Finset ℕ :=
  physicalAugmentedModuli _ D.m D.e D.M T

/-- The actual root rows inspecting each maximal small-prime power
and the last optional prime force inspection of every auxiliary
digit, because the previous-prime multiplier occurs in the exact
next optional ending group. -/
theorem ConcreteEndingData.inspection (D:ConcreteEndingData Y X O C E)
    (hPrime:∀ p∈concreteAuxPrimes Y O∪C,p.Prime)
    (hEopt:∀ p∈O,E p=1)
    (T:Finset ℕ)
    (hRootBase:∀ p∈Nat.primesLE Y,∃ r∈T,p^E p∣r)
    (hRootLast:∀ p∈O,(∀ q∈O,q≤p)→∃ r∈T,p∣r) :
    ∀ j:Fin D.m,
      (∃ r∈T,digitAlphabet _ (D.e j)^digitLevel _ (D.e j)∣r) ∨
      ∃ k:Fin D.m,j.val<k.val ∧ ∃ d∈D.M k,
        digitAlphabet _ (D.e j)^digitLevel _ (D.e j)∣d := by
  let N:=concreteAmbientPeriod Y O C E
  have hfac (p:ℕ) (hp:p∈concreteAuxPrimes Y O) : N.factorization p=E p:=by
    change (physicalPrimePeriod (concreteAuxPrimes Y O∪C) E).factorization p=_
    rw [physicalPrimePeriod_factorization _ E hPrime,ite_eq_left (Finset.mem_union_left _ hp)]
  intro j
  let p:=digitAlphabet N (D.e j)
  let k:=digitLevel N (D.e j)
  have hS:p∈concreteAuxPrimes Y O:=D.aux_mem j
  have hk:0<k:=digitLevel_pos N (D.e j)
  have hkE:k≤E p:=(digitLevel_le N (D.e j)).trans_eq (hfac p hS)
  rcases Finset.mem_union.mp hS with hp|hp
  · left
    obtain ⟨r,hr,hd⟩:=hRootBase p hp
    exact ⟨r,hr,(pow_dvd_pow p hkE).trans hd⟩
  · have hk1:k=1:=by rw [hEopt p hp] at hkE;omega
    rcases optional_prime_last_or_predecessor O p hp with hLast|hNext
    · left
      obtain ⟨r,hr,hd⟩:=hRootLast p hp hLast
      exact ⟨r,hr,by change p^k∣r;rw [hk1,pow_one];exact hd⟩
    · right
      obtain ⟨q,hq,hpq,hPrev⟩:=hNext
      have hqS:q∈concreteAuxPrimes Y O:=Finset.mem_union_right _ hq
      have hqfac:N.factorization q=1:=(hfac q hqS).trans (hEopt q hq)
      have hqN:q∈N.primeFactors:=by
        rw [←Nat.support_factorization,Finsupp.mem_support_iff,hqfac]
        decide
      let i:Digit N:=⟨(q,1),(mem_digitLocations N q 1).mpr
        ⟨hqN,le_rfl,by rw [hqfac]⟩⟩
      obtain ⟨l,hl⟩:=D.aux_all i hqS
      have hlq:digitAlphabet N (D.e l)=q:=by rw [hl];rfl
      have hjl:j.val≤l.val:=D.ordered j l (Or.inl (by rw [hlq];exact hpq))
      have hjl':j.val<l.val:=by
        by_contra hn
        have he:j=l:=Fin.ext (by omega)
        have hpeq:p=q:=by rw [←hlq,←he]
        omega
      have hpM:p∈D.M l:=D.prev_mem l p (by rw [hlq];exact hq) (by rw [hlq];exact hPrev)
      exact ⟨l,hjl',p,hpM,by change p^k∣p;rw [hk1,pow_one]⟩

/-- The true enlarged set is irreducible, has the literal terminal
moduli as a subset, and has exact size equal to the old table size
plus the actual auxiliary prime-power cost. -/
theorem ConcreteEndingData.augmented_irreducible_card (D:ConcreteEndingData Y X O C E)
    (hPrime:∀ p∈concreteAuxPrimes Y O∪C,p.Prime)
    (hEpos:∀ p∈concreteAuxPrimes Y O,0<E p)
    (hEopt:∀ p∈O,E p=1) (T:Finset ℕ)
    (hRootBase:∀ p∈Nat.primesLE Y,∃ r∈T,p^E p∣r)
    (hRootLast:∀ p∈O,(∀ q∈O,q≤p)→∃ r∈T,p∣r)
    (hTerm:∀ r∈T,∃ q∈r.primeFactors,q∉concreteAuxPrimes Y O)
    (hTermI:RowIrreducible (digitAlphabet (concreteAmbientPeriod Y O C E))
      (coreOnlySupport (concreteAmbientPeriod Y O C E) (concreteAuxPrimes Y O)) T)
    (hTermDiv:∀ r∈T,r∣concreteAmbientPeriod Y O C E) :
    Irreducible (D.augmented T) ∧ T⊆D.augmented T ∧
      (D.augmented T).card=T.card+∑ p∈concreteAuxPrimes Y O,E p*(p-1) := by
  let N:=concreteAmbientPeriod Y O C E
  let S:=concreteAuxPrimes Y O
  have hN:0<N:=physicalPrimePeriod_pos _ E hPrime
  have hInspect:=D.inspection hPrime hEopt T hRootBase hRootLast
  have hI:=physical_extension_irreducible N D.m S D.e D.M T hN
    D.aux_mem D.aux_all D.ordered D.card_M D.mult hTerm hInspect
    hTermI hTermDiv D.divides
  refine ⟨hI,Finset.subset_union_left,?_⟩
  let A:=physicalAuxiliaryExtension N D.m S D.e D.M T
    D.aux_mem D.aux_all D.ordered D.card_M D.mult hTerm hInspect
  have hc:=A.card_enlarged
  change (D.augmented T).card=T.card+∑ j:Fin D.m,(digitAlphabet N (D.e j)-1) at hc
  rw [hc,physical_aux_digit_sum N D.m S D.e D.aux_mem D.aux_all]
  congr 1
  have hfac (p:ℕ) (hp:p∈S):N.factorization p=E p:=by
    change (physicalPrimePeriod (S∪C) E).factorization p=_
    rw [physicalPrimePeriod_factorization _ E hPrime,ite_eq_left (Finset.mem_union_left _ hp)]
  have hset:N.primeFactors.filter (fun p=>p∈S)=S:=by
    ext p
    constructor
    · intro hp
      exact (Finset.mem_filter.mp hp).2
    · intro hp
      apply Finset.mem_filter.mpr
      refine ⟨?_ ,hp⟩
      rw [←Nat.support_factorization,Finsupp.mem_support_iff,hfac p hp]
      exact (hEpos p hp).ne'
  rw [hset]
  exact Finset.sum_congr rfl (fun p hp=>by rw [hfac p hp])

end Erdos1189
