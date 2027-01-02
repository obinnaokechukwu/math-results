module
public import Erdos1189.ConcreteAuxiliaryExtension
public import Erdos1189.TerminalModulusLabels

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- An integer with nonempty core support and only auxiliary
remaining factors cannot be an added ending row; membership in the
actual augmented family therefore recovers terminal membership. -/
theorem ConcreteEndingData.core_membership_iff {Y X:ℕ} {O C:Finset ℕ} {E:ℕ→ℕ}
    (D:ConcreteEndingData Y X O C E) (T P:Finset ℕ) (d:ℕ)
    (hSC:Disjoint (concreteAuxPrimes Y O) C)
    (hP0:P.Nonempty) (hP:∀ p∈P,p.Prime) (hPC:P⊆C)
    (hd:0<d) (hD:d.primeFactors⊆concreteAuxPrimes Y O) :
    (∏ p∈P,p)*d∈D.augmented T ↔ (∏ p∈P,p)*d∈T := by
  let N:=concreteAmbientPeriod Y O C E
  let S:=concreteAuxPrimes Y O
  have hdC:Disjoint d.primeFactors C:=Finset.disjoint_left.mpr
    (fun q hq hqC=>Finset.disjoint_left.mp hSC (hD hq) hqC)
  constructor
  · intro hn
    rcases Finset.mem_union.mp hn with hn|hn
    · exact hn
    · obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp hn
      obtain ⟨v,hv,he⟩:=Finset.mem_image.mp hj
      have h:=D.mult j v hv
      have hprime:((digitAlphabet N (D.e j))^digitLevel N (D.e j)*v).primeFactors⊆S:=by
        rw [auxiliary_modulus_primeFactors _ _ _ (digit_prime N (D.e j)) (digitLevel_pos N (D.e j)) h.1]
        intro q hq
        rcases Finset.mem_insert.mp hq with hq|hq
        · exact hq.symm ▸ D.aux_mem j
        · exact h.2.1 hq
      have hdisj:Disjoint ((digitAlphabet N (D.e j))^digitLevel N (D.e j)*v).primeFactors C:=
        Finset.disjoint_left.mpr (fun q hq hqC=>Finset.disjoint_left.mp hSC (hprime hq) hqC)
      exact False.elim (auxiliary_ne_core_modulus C P _ d hdisj hP0 hd hP hPC hdC he)
  · exact fun h=>Finset.mem_union_left _ h

/-- Recover both the original labelled support and its multiplier
from a literal terminal modulus. This enables injectivity of
independent subset selections, rather than mere inclusion. -/
theorem terminal_membership_iff {ι ρ:Type*} [DecidableEq ι]
    (p:ι→ℕ) (hp:Function.Injective p) (hPrime:∀ i,(p i).Prime)
    (s:ρ→Finset ι) (d:ρ→ℕ) (C S:Finset ℕ)
    (hC:∀ i,p i∈C) (hSC:Disjoint S C)
    (hd:∀ r,0<d r) (hD:∀ r,(d r).primeFactors⊆S)
    (hUnique:∀ a b,s a=s b→d a=d b→a=b)
    (R:Finset ρ) (B:Finset ι) (v:ℕ) (hv:0<v) (hV:v.primeFactors⊆S) :
    (∏ i∈B,p i)*v∈R.map (terminalModulusEmbedding p hp hPrime s d C S hC hSC hd hD hUnique) ↔
      ∃ r∈R,s r=B ∧ d r=v := by
  classical
  let f:=terminalModulusEmbedding p hp hPrime s d C S hC hSC hd hD hUnique
  constructor
  · intro hn
    obtain ⟨r,hr,he⟩:=Finset.mem_map.mp hn
    let P:=(s r).image p
    let Q:=B.image p
    have hP:∀ q∈P,q.Prime:=by
      intro q hq
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq
      exact hPrime i
    have hQ:∀ q∈Q,q.Prime:=by
      intro q hq
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq
      exact hPrime i
    have hPC:P⊆C:=by
      intro q hq
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq
      exact hC i
    have hQC:Q⊆C:=by
      intro q hq
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq
      exact hC i
    have hdC:Disjoint (d r).primeFactors C:=Finset.disjoint_left.mpr
      (fun q hq hqC=>Finset.disjoint_left.mp hSC (hD r hq) hqC)
    have hvC:Disjoint v.primeFactors C:=Finset.disjoint_left.mpr
      (fun q hq hqC=>Finset.disjoint_left.mp hSC (hV hq) hqC)
    have hprodA:(∏ q∈P,q)=(∏ i∈s r,p i):=
      Finset.prod_image (fun i _ j _ h=>hp h)
    have hprodB:(∏ q∈Q,q)=(∏ i∈B,p i):=
      Finset.prod_image (fun i _ j _ h=>hp h)
    have he':(∏ q∈P,q)*d r=(∏ q∈Q,q)*v:=by rw [hprodA,hprodB];exact he
    have hId:=core_modulus_identity C P Q (d r) v (hd r) hv hP hQ hPC hQC hdC hvC he'
    exact ⟨r,hr,Finset.image_injective hp hId.1,hId.2⟩
  · rintro ⟨r,hr,hB,hdv⟩
    exact Finset.mem_map.mpr ⟨r,hr,by change (∏ i∈s r,p i)*d r=_;rw [hB,hdv]⟩

end Erdos1189
