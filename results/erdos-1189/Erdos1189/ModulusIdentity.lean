module
public import Erdos1189.DivisorSupply
public import Mathlib.Data.Nat.PrimeFin
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- Every prime of a smaller positive integer precedes p. This is
the manuscript's increasing-prime ordering for its base rows. -/
theorem earlier_primes_of_small_multiplier {p d:ℕ} (hd:0<d) (hlt:d<p) :
    ∀ q∈d.primeFactors,q<p := by
  intro q hq
  exact (Nat.le_of_dvd hd (Nat.dvd_of_mem_primeFactors hq)).trans_lt hlt

/-- A row ending at digit (p,j) has exactly the prime p at its last
level. All remaining factors are strictly earlier primes. -/
theorem auxiliary_modulus_primeFactors (p j d:ℕ) (hp:p.Prime) (hj:0<j) (hd:0<d) :
    (p^j*d).primeFactors=insert p d.primeFactors := by
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hd.ne',
      Nat.primeFactors_pow _ hj.ne',hp.primeFactors]
  simp

theorem auxiliary_modulus_last (p j d:ℕ) (hp:p.Prime) (hj:0<j) (hd:0<d)
    (hBefore:∀ q∈d.primeFactors,q<p) :
    p∈(p^j*d).primeFactors ∧ ∀ q∈(p^j*d).primeFactors,q≤p := by
  rw [auxiliary_modulus_primeFactors p j d hp hj hd]
  refine ⟨Finset.mem_insert_self _ _,?_⟩
  intro q hq
  rcases Finset.mem_insert.mp hq with h|h
  · omega
  · exact (hBefore q h).le

theorem auxiliary_modulus_level (p j d:ℕ) (hp:p.Prime) (hd:0<d)
    (hBefore:∀ q∈d.primeFactors,q<p) :
    (p^j*d).factorization p=j := by
  have hpd:¬p∣d:=by
    intro h
    exact (lt_irrefl p) (hBefore p (hp.mem_primeFactors h hd.ne'))
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hd.ne',add_apply,
    Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd hpd,add_zero]

/-- Distinct ending groups and distinct multipliers cannot collide.
This covers both the base rows q^j d (1≤d<q) and an optional-prime
row with any positive multiplier made of earlier primes. -/
theorem auxiliary_modulus_identity {p q j k d e:ℕ}
    (hp:p.Prime) (hq:q.Prime) (hj:0<j) (hk:0<k)
    (hd:0<d) (he:0<e)
    (hD:∀ r∈d.primeFactors,r<p) (hE:∀ r∈e.primeFactors,r<q)
    (h:p^j*d=q^k*e) : p=q ∧ j=k ∧ d=e := by
  have h1:=auxiliary_modulus_last p j d hp hj hd hD
  have h2:=auxiliary_modulus_last q k e hq hk he hE
  have hpq:p=q:=by
    apply le_antisymm
    · exact h2.2 p (h ▸ h1.1)
    · exact h1.2 q (h.symm ▸ h2.1)
  subst q
  have hjk:j=k:=by
    rw [←auxiliary_modulus_level p j d hp hd hD,
      ←auxiliary_modulus_level p k e hp he hE,h]
  subst k
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h⟩

/-- Exact prime support of a squarefree product of a finite prime set. -/
theorem squarefree_product_primeFactors (P:Finset ℕ) (hP:∀ p∈P,p.Prime) :
    (∏ p∈P,p).primeFactors=P := by
  ext q
  rw [←Nat.support_factorization,Finsupp.mem_support_iff,
      distinct_prime_product_factorization P hP]
  by_cases h:q∈P <;> simp [h]

/-- The nonauxiliary part of a physical modulus is exactly its
original support, recovered by intersecting its prime-factor roster
with the set of control/bin primes. -/
theorem core_modulus_support (C P:Finset ℕ) (d:ℕ)
    (hd:0<d) (hP:∀ p∈P,p.Prime) (hPC:P⊆C)
    (hD:Disjoint d.primeFactors C) :
    ((∏ p∈P,p)*d).primeFactors∩C=P := by
  rw [Nat.primeFactors_mul (Finset.prod_ne_zero_iff.mpr
    (fun p hp=>(hP p hp).ne_zero)) hd.ne',squarefree_product_primeFactors P hP]
  ext q
  simp only [Finset.mem_inter,Finset.mem_union]
  constructor
  · rintro ⟨hq,hC⟩
    exact hq.resolve_right (fun h=>Finset.disjoint_left.mp hD h hC)
  · exact fun h=>⟨Or.inl h,hPC h⟩

theorem core_modulus_identity (C P Q:Finset ℕ) (d e:ℕ)
    (hd:0<d) (he:0<e) (hP:∀ p∈P,p.Prime) (hQ:∀ p∈Q,p.Prime)
    (hPC:P⊆C) (hQC:Q⊆C) (hD:Disjoint d.primeFactors C)
    (hE:Disjoint e.primeFactors C)
    (h:(∏ p∈P,p)*d=(∏ q∈Q,q)*e) : P=Q ∧ d=e := by
  have hPQ:P=Q:=by
    rw [←core_modulus_support C P d hd hP hPC hD,
      ←core_modulus_support C Q e he hQ hQC hE,h]
  subst Q
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left
    (Finset.prod_pos (fun p hp=>(hP p hp).pos)) h⟩

/-- No purely auxiliary row collides with a nonempty control or
pattern support, since its original nonauxiliary prime support is empty. -/
theorem auxiliary_ne_core_modulus (C P:Finset ℕ) (a d:ℕ)
    (hA:Disjoint a.primeFactors C) (hP0:P.Nonempty)
    (hd:0<d) (hP:∀ p∈P,p.Prime) (hPC:P⊆C) (hD:Disjoint d.primeFactors C) :
    a≠(∏ p∈P,p)*d := by
  intro h
  have hSupport:=core_modulus_support C P d hd hP hPC hD
  rw [←h] at hSupport
  obtain ⟨p,hp⟩:=hP0
  have hm:p∈a.primeFactors∩C:=hSupport.symm ▸ hp
  exact Finset.disjoint_left.mp hA (Finset.mem_inter.mp hm).1 (Finset.mem_inter.mp hm).2

end Erdos1189
