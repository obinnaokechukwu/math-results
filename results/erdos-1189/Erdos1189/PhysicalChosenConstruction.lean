module
public import Erdos1189.ConcreteAuxiliaryCutoff
public import Erdos1189.TerminalModulusLabels
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- All permitted terminal multipliers really are positive divisors
of the ambient period and have only auxiliary prime factors. -/
theorem terminal_multiplier_properties (Y X b:ℕ) (A O C:Finset ℕ)
    (hO:∀ p∈O,p.Prime ∧ Y<p) (hC:∀ p∈C,p.Prime)
    (_hSC:Disjoint (concreteAuxPrimes Y O) C)
    (d:ℕ) (hd:d∈boundedBaseDivisors Y X∪
      requiredRootMultipliers Y O (chosenAuxLevels Y b A)) :
    0<d ∧ d.primeFactors⊆concreteAuxPrimes Y O ∧
      d∣concreteAmbientPeriod Y O C (chosenAuxLevels Y b A) := by
  let S:=concreteAuxPrimes Y O
  let E:=chosenAuxLevels Y b A
  let N:=concreteAmbientPeriod Y O C E
  have hPrime:∀ p∈S∪C,p.Prime:=by
    intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact concreteAuxPrime Y O (fun p hp=>(hO p hp).1) p h
    · exact hC p h
  have hfac (p:ℕ) (hp:p∈S) : N.factorization p=E p:=by
    change (physicalPrimePeriod (S∪C) E).factorization p=_
    rw [physicalPrimePeriod_factorization _ E hPrime,ite_eq_left (Finset.mem_union_left _ hp)]
  have hN:0<N:=physicalPrimePeriod_pos _ E hPrime
  have hbase:basePeriod Y∣N:=by
    apply dvd_physicalPrimePeriod (S∪C) E hPrime (basePeriod_pos Y)
    intro p hp
    have h:= (basePeriod_primeFactor_iff Y p).mp hp
    have hpB:p∈Nat.primesLE Y:=Nat.mem_primesLE.mpr ⟨h.2,h.1⟩
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hpB),chosenAuxLevels_base Y b A p hpB⟩
  rcases Finset.mem_union.mp hd with hd|hd
  · refine ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1,?_,(Finset.mem_filter.mp hd).2.trans hbase⟩
    intro q hq
    exact Finset.mem_union_left _ (Nat.mem_primesLE.mpr
      ⟨boundedBaseDivisors_prime_le hd hq,Nat.prime_of_mem_primeFactors hq⟩)
  · rcases Finset.mem_union.mp hd with hd|hd
    · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hd
      have hpp: p.Prime:=(Nat.mem_primesLE.mp hp).2
      have hpS:p∈S:=Finset.mem_union_left _ hp
      have hm:p∈(basePeriod Y).primeFactors:=(basePeriod_primeFactor_iff Y p).mpr
        ⟨hpp,(Nat.mem_primesLE.mp hp).1⟩
      have hE:0<E p:=(Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))).trans_le
        (chosenAuxLevels_base Y b A p hp)
      refine ⟨pow_pos hpp.pos _,?_,?_⟩
      · rw [Nat.primeFactors_pow _ hE.ne',hpp.primeFactors]
        intro q hq
        exact (Finset.mem_singleton.mp hq).symm ▸ hpS
      · apply (hpp.pow_dvd_iff_le_factorization hN.ne').mpr
        rw [hfac p hpS]
    · split at hd
      · rename_i hOn
        have hdO:d∈O:=by
          have he:=Finset.mem_singleton.mp hd
          rw [he]
          exact Finset.max'_mem _ hOn
        have hp: d.Prime:=(hO d hdO).1
        have hdS:d∈S:=Finset.mem_union_right _ hdO
        have hE:E d=1:=chosenAuxLevels_new Y b A d (fun h=>(not_le_of_gt (hO d hdO).2) (Nat.mem_primesLE.mp h).1)
        refine ⟨hp.pos,?_,?_⟩
        · rw [hp.primeFactors]
          intro q hq
          exact (Finset.mem_singleton.mp hq).symm ▸ hdS
        · have hh:d^1∣N:=(hp.pow_dvd_iff_le_factorization hN.ne').mpr
            (by rw [hfac d hdS,hE])
          simpa using hh
      · simp at hd

/-- Full arithmetic realization of an irreducible labelled control
table, with its selected optional digits. Every resulting modulus
is a genuine distinct integer, the cutoff is literal, and the
resulting cardinal is exactly original rows + base cost + optional
cost. All arithmetic choices (including the inspection root
multipliers) are required as physical data rather than as a
surrogate assertion of irreducibility. -/
theorem physical_chosen_construction {ι ρ:Type*} [DecidableEq ι] [DecidableEq ρ]
    (Y X Z b:ℕ) (A O C:Finset ℕ)
    (hY:2≤Y) (hA:A⊆(Nat.primesLE Y).erase 2)
    (hO:∀ p∈O,p.Prime ∧ Y<p ∧ p≤X) (hC:∀ p∈C,p.Prime)
    (hSC:Disjoint (concreteAuxPrimes Y O) C)
    (hSupply:∀ p∈O,p-1≤(boundedBaseDivisors Y X).card)
    (hBound:max (2^b*Y) (Y*Y)*Y≤Z) (hSq:X*X≤Z)
    (p:ι→ℕ) (hp:Function.Injective p) (hpC:∀ i,p i∈C)
    (s:ρ→Finset ι) (R:Finset ρ) (hI:RowIrreducible p s R)
    (d:ρ→ℕ)
    (hd:∀ r,d r∈boundedBaseDivisors Y X∪requiredRootMultipliers Y O (chosenAuxLevels Y b A))
    (hUnique:∀ a b,s a=s b→d a=d b→a=b)
    (hNonempty:∀ r∈R,(s r).Nonempty)
    (hRoot:requiredRootMultipliers Y O (chosenAuxLevels Y b A)⊆R.image d)
    (hTBound:∀ r∈R,(∏ i∈s r,p i)*d r≤Z) :
    ∃ U:Finset ℕ,Irreducible U ∧ (∀ n∈U,n≤Z) ∧
      U.card=R.card+primePowerCost (basePeriod Y)+b+
        (∑ q∈A,(q-1))+(∑ q∈O,(q-1)) ∧
      (∀ r∈R,(∏ i∈s r,p i)*d r∈U) := by
  classical
  let S:=concreteAuxPrimes Y O
  let E:=chosenAuxLevels Y b A
  let N:=concreteAmbientPeriod Y O C E
  have hO' (p:ℕ) (hp:p∈O):p.Prime ∧ Y<p:=⟨(hO p hp).1,(hO p hp).2.1⟩
  have hPrime:∀ q∈S∪C,q.Prime:=by
    intro q hq
    rcases Finset.mem_union.mp hq with h|h
    · exact concreteAuxPrime Y O (fun p hp=>(hO p hp).1) q h
    · exact hC q h
  have hEbase:∀ q∈Nat.primesLE Y,(basePeriod Y).factorization q≤E q:=
    chosenAuxLevels_base Y b A
  have hEopt:∀ q∈O,E q=1:=fun q hq=>chosenAuxLevels_new Y b A q
    (fun he=>(not_le_of_gt (hO q hq).2.1) (Nat.mem_primesLE.mp he).1)
  have hEcore:∀ q∈C,E q=1:=fun q hq=>chosenAuxLevels_new Y b A q
    (fun he=>Finset.disjoint_left.mp hSC (Finset.mem_union_left _ he) hq)
  have hEpos:∀ q∈S,0<E q:=by
    intro q hq
    rcases Finset.mem_union.mp hq with h|h
    · have hh:=Nat.mem_primesLE.mp h
      have hmem:q∈(basePeriod Y).primeFactors:=(basePeriod_primeFactor_iff Y q).mpr ⟨hh.2,hh.1⟩
      have hfac:0<(basePeriod Y).factorization q:=Nat.pos_of_ne_zero
        (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
      exact hfac.trans_le (hEbase q h)
    · rw [hEopt q h]
      decide
  have hN:0<N:=physicalPrimePeriod_pos _ E hPrime
  have hfacCore (q:ℕ) (hq:q∈C):N.factorization q=1:=by
    change (physicalPrimePeriod (S∪C) E).factorization q=1
    rw [physicalPrimePeriod_factorization _ E hPrime,ite_eq_left (Finset.mem_union_right _ hq),hEcore q hq]
  have hpN:∀ i,p i∈N.primeFactors:=by
    intro i
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,hfacCore _ (hpC i)]
    decide
  have hdProp (r:ρ):0<d r ∧ (d r).primeFactors⊆S ∧ d r∣N:=
    terminal_multiplier_properties Y X b A O C hO' hC hSC (d r) (hd r)
  let f:=terminalModulusEmbedding p hp (fun i=>hC (p i) (hpC i)) s d C S hpC hSC
    (fun r=>(hdProp r).1) (fun r=>(hdProp r).2.1) hUnique
  let T:=R.map f
  have hTI:RowIrreducible (digitAlphabet N) (coreOnlySupport N S) T:=
    terminal_modulus_irreducible N p hp hpN s d C S hpC hSC
      (fun r=>(hdProp r).1) (fun r=>(hdProp r).2.1) hUnique R hI
  have hTerm:∀ n∈T,∃ q∈n.primeFactors,q∉S:=by
    intro n hn
    obtain ⟨r,hr,rfl⟩:=Finset.mem_map.mp hn
    obtain ⟨i,hi⟩:=hNonempty r hr
    have hpdiv:p i∣f r:=dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem p hi) _
    have hpos:0<f r:=Nat.mul_pos (Finset.prod_pos (fun i _=>(hC (p i) (hpC i)).pos)) (hdProp r).1
    exact ⟨p i,(hC _ (hpC i)).mem_primeFactors hpdiv hpos.ne',
      fun h=>Finset.disjoint_left.mp hSC h (hpC i)⟩
  have hTermDiv:∀ n∈T,n∣N:=by
    intro n hn
    obtain ⟨r,hr,rfl⟩:=Finset.mem_map.mp hn
    let P:=(s r).image p
    have hP:∀ q∈P,q.Prime:=by
      intro q hq
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq
      exact hC _ (hpC i)
    have hPC:P⊆C:=by
      intro q hq
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq
      exact hpC i
    have hprod:(∏ q∈P,q)=(∏ i∈s r,p i):=Finset.prod_image (fun i _ j _ h=>hp h)
    change (∏ i∈s r,p i)*d r∣N
    rw [←hprod]
    have hp0:0<∏ q∈P,q:=Finset.prod_pos (fun q hq=>(hP q hq).pos)
    have hcoreDiv:(∏ q∈P,q)∣N:=by
      apply dvd_physicalPrimePeriod (S∪C) E hPrime hp0
      intro q hq
      rw [squarefree_product_primeFactors P hP] at hq
      refine ⟨Finset.mem_union_right _ (hPC hq),?_⟩
      rw [distinct_prime_product_factorization P hP,ite_eq_left hq,hEcore q (hPC hq)]
    have hdisj:Disjoint (∏ q∈P,q).primeFactors (d r).primeFactors:=by
      rw [squarefree_product_primeFactors P hP]
      exact Finset.disjoint_left.mpr (fun q h1 h2=>Finset.disjoint_left.mp hSC ((hdProp r).2.1 h2) (hPC h1))
    have hcop:Nat.Coprime (∏ q∈P,q) (d r):=
      (Nat.disjoint_primeFactors hp0.ne' (hdProp r).1.ne').mp hdisj
    exact hcop.mul_dvd_of_dvd_of_dvd hcoreDiv (hdProp r).2.2
  have hRootBase:∀ q∈Nat.primesLE Y,∃ n∈T,q^E q∣n:=by
    intro q hq
    obtain ⟨r,hr,he⟩:=Finset.mem_image.mp (hRoot (requiredRoot_base Y O E hq))
    exact ⟨f r,Finset.mem_map.mpr ⟨r,hr,rfl⟩,by
      change q^E q∣(∏ i∈s r,p i)*d r
      rw [←he];exact dvd_mul_left _ _⟩
  have hRootLast:∀ q∈O,(∀ r∈O,r≤q)→∃ n∈T,q∣n:=by
    intro q hq hMax
    obtain ⟨r,hr,he⟩:=Finset.mem_image.mp (hRoot (requiredRoot_last Y O E hq hMax))
    exact ⟨f r,Finset.mem_map.mpr ⟨r,hr,rfl⟩,by
      change q∣(∏ i∈s r,p i)*d r
      rw [←he];exact dvd_mul_left _ _⟩
  obtain ⟨D⟩:=concrete_ending_data_exists Y X O C E hO' hC hEbase hEopt hEcore hSupply
  obtain ⟨hIr,hSub,hCard⟩:=D.augmented_irreducible_card hPrime hEpos hEopt T hRootBase hRootLast hTerm hTI hTermDiv
  have hTB:∀ n∈T,n≤Z:=by
    intro n hn
    obtain ⟨r,hr,rfl⟩:=Finset.mem_map.mp hn
    exact hTBound r hr
  refine ⟨D.augmented T,hIr,concrete_auxiliary_cutoff Y X Z b A O C D hO hC hBound hSq T hTB,?_ ,?_⟩
  · rw [hCard,chosenAuxLevels_cost Y b A O hY hA (fun p hp=>(hO p hp).2.1)]
    dsimp [T]
    rw [Finset.card_map]
    omega
  · intro r hr
    exact hSub (Finset.mem_map.mpr ⟨r,hr,rfl⟩)

end Erdos1189
