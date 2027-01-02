module
public import Erdos1189.DivisorPairMass
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- One representative prime from each of a finite ordered family of
pairwise disjoint windows. Unlike the full j-th power, this lower
subfamily has no repeated primes at all. -/
def primeChoiceSets (L:List (Finset ℕ)) : Finset (Finset ℕ) :=
  match L with
  | [] => {∅}
  | U::V => (U.product (primeChoiceSets V)).image (fun z=>insert z.1 z.2)

theorem primeChoiceSets_origin (L:List (Finset ℕ)) {P:Finset ℕ}
    (hP:P∈primeChoiceSets L) {p:ℕ} (hp:p∈P) :
    ∃ U∈L,p∈U := by
  induction L generalizing P with
  | nil => simp [primeChoiceSets] at hP; simp [hP] at hp
  | cons U V ih =>
    obtain ⟨z,hz,he⟩:=Finset.mem_image.mp hP
    have hz':=Finset.mem_product.mp hz
    rw [←he] at hp
    rcases Finset.mem_insert.mp hp with h|h
    · exact ⟨U,List.mem_cons_self, h ▸ hz'.1⟩
    · obtain ⟨W,hW,hp⟩:=ih hz'.2 h
      exact ⟨W,List.mem_cons_of_mem _ hW,hp⟩

theorem primeChoiceSets_disjoint_cons {U:Finset ℕ} {V:List (Finset ℕ)}
    (h:∀ W∈V,Disjoint U W) {q:ℕ} (hq:q∈U)
    {P:Finset ℕ} (hP:P∈primeChoiceSets V) : q∉P := by
  intro hqP
  obtain ⟨W,hW,hqW⟩:=primeChoiceSets_origin V hP hqP
  exact Finset.disjoint_left.mp (h W hW) hq hqW

theorem primeChoiceSets_insert_inj {U:Finset ℕ} {V:List (Finset ℕ)}
    (h:∀ W∈V,Disjoint U W) :
    Set.InjOn (fun z:ℕ×Finset ℕ=>insert z.1 z.2)
      (↑(U.product (primeChoiceSets V)):Set (ℕ×Finset ℕ)) := by
  intro a ha b hb he
  change insert a.1 a.2 = insert b.1 b.2 at he
  have ha':=Finset.mem_product.mp ha
  have hb':=Finset.mem_product.mp hb
  have hq:a.1=b.1:=by
    have haMem:a.1∈insert b.1 b.2:=by rw [←he];exact Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp haMem).resolve_right
      (primeChoiceSets_disjoint_cons h ha'.1 hb'.2)
  have hP:a.2=b.2:=by
    ext p
    constructor
    · intro hp
      have hp':p∈insert b.1 b.2:=by rw [←he];exact Finset.mem_insert_of_mem hp
      exact (Finset.mem_insert.mp hp').resolve_left (fun e=>
        primeChoiceSets_disjoint_cons h hb'.1 ha'.2 (e ▸ hp))
    · intro hp
      have hp':p∈insert a.1 a.2:=by rw [he];exact Finset.mem_insert_of_mem hp
      exact (Finset.mem_insert.mp hp').resolve_left (fun e=>
        primeChoiceSets_disjoint_cons h ha'.1 hb'.2 (e ▸ hp))
  exact Prod.ext hq hP

theorem primeChoiceSets_card_each (L:List (Finset ℕ))
    (hL:L.Pairwise Disjoint) {P:Finset ℕ} (hP:P∈primeChoiceSets L) :
    P.card=L.length := by
  induction L generalizing P with
  | nil => simp [primeChoiceSets] at hP; simp [hP]
  | cons U V ih =>
    obtain ⟨hu,hv⟩:=List.pairwise_cons.mp hL
    obtain ⟨z,hz,he⟩:=Finset.mem_image.mp hP
    have hz':=Finset.mem_product.mp hz
    rw [←he,Finset.card_insert_of_notMem
      (primeChoiceSets_disjoint_cons hu hz'.1 hz'.2),ih hv hz'.2]
    rfl

/-- Exact reciprocal-product mass of the genuine distinct-prime
subfamily, factored by disjoint windows. -/
theorem primeChoiceSets_mass (L:List (Finset ℕ)) (hL:L.Pairwise Disjoint)
    (w:ℕ→ℝ) :
    (∑ P∈primeChoiceSets L,∏ p∈P,w p)=
      (L.map (fun U=>∑ p∈U,w p)).prod := by
  induction L with
  | nil => simp [primeChoiceSets]
  | cons U V ih =>
    obtain ⟨hu,hv⟩:=List.pairwise_cons.mp hL
    unfold primeChoiceSets
    rw [Finset.sum_image (primeChoiceSets_insert_inj hu)]
    have hs : (∑ z∈U.product (primeChoiceSets V),∏ p∈insert z.1 z.2,w p)=
        ∑ q∈U,∑ P∈primeChoiceSets V,∏ p∈insert q P,w p :=
      Finset.sum_product U (primeChoiceSets V) (fun z=>∏ p∈insert z.1 z.2,w p)
    rw [hs]
    rw [List.map_cons,List.prod_cons,←ih hv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro P hP
    exact Finset.prod_insert (primeChoiceSets_disjoint_cons hu hq hP)

end Erdos1189
