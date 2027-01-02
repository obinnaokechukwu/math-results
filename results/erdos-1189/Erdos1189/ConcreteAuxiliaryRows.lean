module
public import Erdos1189.OptionalPredecessor
public import Erdos1189.PhysicalAuxiliaryCount
public import Mathlib.NumberTheory.PrimeCounting
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- All auxiliary primes: the actual small-prime roster and the
actual chosen reserved primes. -/
def concreteAuxPrimes (Y:ℕ) (O:Finset ℕ) : Finset ℕ :=
  Nat.primesLE Y ∪ O

/-- The exact ambient period; core primes have level one, and
auxiliary primes have the chosen final number of levels. -/
def concreteAmbientPeriod (Y:ℕ) (O C:Finset ℕ) (E:ℕ→ℕ) : ℕ :=
  physicalPrimePeriod (concreteAuxPrimes Y O∪C) E

/-- Genuine chosen ending multiplier groups, with arithmetic
support conditions and the exact predecessor link. -/
structure ConcreteEndingData (Y X:ℕ) (O C:Finset ℕ) (E:ℕ→ℕ) where
  m:ℕ
  e:Fin m ↪ Digit (concreteAmbientPeriod Y O C E)
  M:Fin m→Finset ℕ
  aux_mem:∀ j,digitAlphabet _ (e j)∈concreteAuxPrimes Y O
  aux_all:∀ i:Digit (concreteAmbientPeriod Y O C E),
      digitAlphabet _ i∈concreteAuxPrimes Y O→∃ j,e j=i
  ordered:∀ k j:Fin m,
      (digitAlphabet _ (e k)<digitAlphabet _ (e j) ∨
       (digitAlphabet _ (e k)=digitAlphabet _ (e j) ∧
        digitLevel _ (e k)≤digitLevel _ (e j))) → k.val≤j.val
  card_M:∀ j,(M j).card=digitAlphabet _ (e j)-1
  mult:∀ j d,d∈M j→0<d ∧ d.primeFactors⊆concreteAuxPrimes Y O ∧
       ∀ q∈d.primeFactors,q<digitAlphabet _ (e j)
  divides:∀ j d,d∈M j→digitAlphabet _ (e j)^digitLevel _ (e j)*d∣
    concreteAmbientPeriod Y O C E
  base_multiplier:∀ j,digitAlphabet _ (e j)≤Y→
    M j=baseEndingMultipliers (digitAlphabet _ (e j))
  opt_multiplier:∀ j d,d∈M j→Y<digitAlphabet _ (e j)→
    d∈boundedBaseDivisors Y X ∨ optionalPredecessor O (digitAlphabet _ (e j))=some d
  prev_mem:∀ j p,digitAlphabet _ (e j)∈O→
    optionalPredecessor O (digitAlphabet _ (e j))=some p→p∈M j

theorem concreteAuxPrime (Y:ℕ) (O:Finset ℕ)
    (hO:∀ p∈O,p.Prime) (q:ℕ) (hq:q∈concreteAuxPrimes Y O) : q.Prime := by
  rcases Finset.mem_union.mp hq with h|h
  · exact (Nat.mem_primesLE.mp h).2
  · exact hO q h

/-- Construct all ending multiplier groups from actual finite
divisor supplies. In particular the support and divisibility laws
are consequences of integer multiplication, not input predicates. -/
theorem concrete_ending_data_exists (Y X:ℕ) (O C:Finset ℕ) (E:ℕ→ℕ)
    (hO:∀ p∈O,p.Prime ∧ Y<p)
    (hC:∀ p∈C,p.Prime)
    (hEbase:∀ p∈Nat.primesLE Y,(basePeriod Y).factorization p≤E p)
    (hEopt:∀ p∈O,E p=1) (hEcore:∀ p∈C,E p=1)
    (hSupply:∀ p∈O,p-1≤(boundedBaseDivisors Y X).card) :
    Nonempty (ConcreteEndingData Y X O C E) := by
  classical
  let S:=concreteAuxPrimes Y O
  let N:=concreteAmbientPeriod Y O C E
  have hPrime:∀ p∈S∪C,p.Prime:=by
    intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact concreteAuxPrime Y O (fun p hp=>(hO p hp).1) p h
    · exact hC p h
  have hEpos:∀ p∈S∪C,0<E p:=by
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · rcases Finset.mem_union.mp hp with hp|hp
      · have h:=Nat.mem_primesLE.mp hp
        have hm:p∈(basePeriod Y).primeFactors:=(basePeriod_primeFactor_iff Y p).mpr ⟨h.2,h.1⟩
        have hfac:0<(basePeriod Y).factorization p:=Nat.pos_of_ne_zero
          (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
        exact hfac.trans_le (hEbase p hp)
      · exact (by rw [hEopt p hp];decide)
    · exact (by rw [hEcore p hp];decide)
  have hN:0<N:=physicalPrimePeriod_pos _ E hPrime
  have hNS:N.primeFactors=S∪C:=physicalPrimePeriod_primeFactors _ E hPrime hEpos
  have hbaseDiv:basePeriod Y∣N:=by
    apply dvd_physicalPrimePeriod (S∪C) E hPrime (basePeriod_pos Y)
    intro p hp
    have h: p∈Nat.primesLE Y:=by
      have hh:=(basePeriod_primeFactor_iff Y p).mp hp
      exact Nat.mem_primesLE.mpr ⟨hh.2,hh.1⟩
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ h),hEbase p h⟩
  obtain ⟨Mp,hMp⟩:=optional_all_multiplier_choices Y X O hO hSupply
  obtain ⟨m,e,heS,heAll,heOrder⟩:=ordered_aux_digits_exists N S
  let M (j:Fin m):Finset ℕ:=
    if digitAlphabet N (e j)≤Y then baseEndingMultipliers (digitAlphabet N (e j))
    else Mp (digitAlphabet N (e j))
  have hMbase (j:Fin m) (hj:digitAlphabet N (e j)≤Y) :
      M j=baseEndingMultipliers (digitAlphabet N (e j)):=ite_eq_left hj
  have hMopt (j:Fin m) (hj:¬digitAlphabet N (e j)≤Y) :
      M j=Mp (digitAlphabet N (e j)):=ite_eq_right hj
  have hOpt (j:Fin m) (hj:¬digitAlphabet N (e j)≤Y) :
      digitAlphabet N (e j)∈O:=by
    exact (Finset.mem_union.mp (heS j)).resolve_left
      (fun he=>hj (Nat.mem_primesLE.mp he).1)
  have hMCard:∀ j,(M j).card=digitAlphabet N (e j)-1:=by
    intro j
    by_cases hj:digitAlphabet N (e j)≤Y
    · rw [hMbase j hj,baseEndingMultipliers_card]
    · rw [hMopt j hj]
      exact (hMp _ (hOpt j hj)).1
  have hdProp (j:Fin m) (d:ℕ) (hd:d∈M j) :
      0<d ∧ d.primeFactors⊆S ∧
        (∀ q∈d.primeFactors,q<digitAlphabet N (e j)) ∧ d∣N:=by
    by_cases hj:digitAlphabet N (e j)≤Y
    · rw [hMbase j hj] at hd
      have h:=baseEndingMultipliers_actual hj hd
      refine ⟨h.1,?_ ,fun q hq=>(h.2.2 q hq).1,h.2.1.trans hbaseDiv⟩
      intro q hq
      exact Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨(h.2.2 q hq).2,Nat.prime_of_mem_primeFactors hq⟩)
    · rw [hMopt j hj] at hd
      have h:= (hMp _ (hOpt j hj)).2.1 d hd
      refine ⟨h.1,?_,h.2.2,?_⟩
      · intro q hq
        rcases h.2.1 with hbase|hprev
        · exact Finset.mem_union_left _ (Nat.mem_primesLE.mpr
            ⟨boundedBaseDivisors_prime_le hbase hq,Nat.prime_of_mem_primeFactors hq⟩)
        · have hO':d∈O:=(optional_predecessor_mem hprev).1
          have he:q=d:=by
            rw [(hO d hO').1.primeFactors] at hq
            exact Finset.mem_singleton.mp hq
          rw [he]
          exact Finset.mem_union_right _ hO'
      · rcases h.2.1 with hbase|hprev
        · exact (Finset.mem_filter.mp hbase).2.trans hbaseDiv
        · have hO':d∈O:=(optional_predecessor_mem hprev).1
          exact Nat.dvd_of_mem_primeFactors (by rw [hNS];exact Finset.mem_union_left _ (Finset.mem_union_right _ hO'))
  have hPrev:∀ j p,digitAlphabet N (e j)∈O→
      optionalPredecessor O (digitAlphabet N (e j))=some p→p∈M j:=by
    intro j p hj hp
    rw [hMopt j (not_le_of_gt (hO _ hj).2)]
    exact (hMp _ hj).2.2 p hp
  have hOptMult:∀ j d,d∈M j→Y<digitAlphabet N (e j)→
      d∈boundedBaseDivisors Y X ∨ optionalPredecessor O (digitAlphabet N (e j))=some d:=by
    intro j d hd hj
    rw [hMopt j (not_le_of_gt hj)] at hd
    exact ((hMp _ (hOpt j (not_le_of_gt hj))).2.1 d hd).2.1
  refine ⟨⟨m,e,M,heS,heAll,heOrder,hMCard,?_ ,?_ ,hMbase,hOptMult,hPrev⟩⟩
  · intro j d hd
    have h:=hdProp j d hd
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro j d hd
    let p:=digitAlphabet N (e j)
    let k:=digitLevel N (e j)
    have hp:p.Prime:=digit_prime N (e j)
    have h:=hdProp j d hd
    have hnd:¬p∣d:=fun he=> (lt_irrefl p) (h.2.2.1 p (hp.mem_primeFactors he h.1.ne'))
    have hdN:d∣N:=h.2.2.2
    have hpN:p^k∣N:=(hp.pow_dvd_iff_le_factorization hN.ne').mpr (digitLevel_le N (e j))
    exact (hp.coprime_pow_of_not_dvd (m:=k) hnd).symm.mul_dvd_of_dvd_of_dvd hpN hdN

end Erdos1189
