module

public import DoubleCritical.Criticality
public import DoubleCritical.BitProperty
public import DoubleCritical.ProductTarget
public import DoubleCritical.RequestConditions
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

/-! §4 graph realization. A bit slot is an actual indexed copy of P.
Every valid product occurrence (including different identical-label products)
becomes its own stable vertex. The neighborhood is exactly the manuscript
neighborhood, not an arbitrary graph request.
The lemmas here expose the graph construction and exact join palettes;
the final assembly must additionally close its deletion/extension colorings. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

open scoped BigOperators
open DoubleCritical.PrivateCover

/-- Complete join of a finite family of copies of a single graph P. -/
def copyJoin {I W : Type*} (P : SimpleGraph W) : SimpleGraph (I×W) where
  Adj x y := x.1≠y.1 ∨ P.Adj x.2 y.2
  symm := by
    constructor
    intro x y h
    rcases h with h|h
    · exact Or.inl (Ne.symm h)
    · exact Or.inr (P.adj_symm h)
  loopless := by
    constructor
    intro x h
    rcases h with h|h
    · exact h rfl
    · exact P.loopless.irrefl x.2 h

def copyRestrict {I W A : Type*} {P : SimpleGraph W}
    (C : (copyJoin (I:=I) P).Coloring A) (i : I) : P.Coloring A :=
  SimpleGraph.Coloring.mk (fun x => C (i,x)) (fun h => C.valid (Or.inr h))

def copyPalette {I W A : Type*} [Fintype W] [DecidableEq A] {P : SimpleGraph W}
    (C : (copyJoin (I:=I) P).Coloring A) (i : I) : Finset A :=
  Finset.univ.image (copyRestrict C i)

theorem copyPalettes_disjoint {I W A : Type*} [Fintype W] [DecidableEq A]
    {P : SimpleGraph W} (C : (copyJoin (I:=I) P).Coloring A) {i j : I} (hne : i≠j) :
    Disjoint (copyPalette C i) (copyPalette C j) := by
  apply Finset.disjoint_left.mpr
  intro a hi hj
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hi
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hj
  exact C.valid (show (copyJoin P).Adj (i,x) (j,y) from Or.inl hne) (hx.trans hy.symm)

theorem chi_copyJoin {I W : Type*} [Fintype I] [Fintype W] (P : SimpleGraph W) :
    chi (copyJoin (I:=I) P) = Fintype.card I*chi P := by
  classical
  apply le_antisymm
  · obtain ⟨C⟩ := colorable_chi P
    let D : (copyJoin (I:=I) P).Coloring (I×Fin (chi P)) :=
      SimpleGraph.Coloring.mk (fun x => (x.1,C x.2)) (by
        intro x y hadj he
        rcases hadj with h|h
        · exact h (congrArg (fun t : I × Fin (chi P) => t.1) he)
        · exact C.valid h (congrArg (fun t : I × Fin (chi P) => t.2) he))
    simpa using chi_le_of_coloring (copyJoin (I:=I) P) D
  · obtain ⟨C⟩ := colorable_chi (copyJoin (I:=I) P)
    have hlocal i : chi P ≤ (copyPalette C i).card :=
      chi_le_used_palette P (copyRestrict C i)
    have hpair : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint (copyPalette C) := by
      intro i _ j _ hne
      exact copyPalettes_disjoint C hne
    have hu := Finset.card_biUnion (s:= (Finset.univ : Finset I)) hpair
    have hle := Finset.card_le_univ ((Finset.univ : Finset I).biUnion (copyPalette C))
    have hsum (s : Finset I) : (∑ _i∈s,chi P) ≤ ∑ i∈s,(copyPalette C i).card := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi]
        exact Nat.add_le_add (hlocal i) ih
    have hsum0 := hsum (Finset.univ : Finset I)
    rw [hu] at hle
    simp at hle hsum0
    exact hsum0.trans hle

/-- In every optimum of a joined family all individual copies have exactly
their own chromatic palette size, even if a copy is empty. -/
theorem optimal_copy_palette {I W : Type*} [Fintype I] [Fintype W]
    {P : SimpleGraph W}
    (C : (copyJoin (I:=I) P).Coloring (Fin (chi (copyJoin (I:=I) P)))) (i : I) :
    (copyPalette C i).card=chi P := by
  classical
  have hl (j : I) : chi P ≤ (copyPalette C j).card :=
    chi_le_used_palette P (copyRestrict C j)
  have hpair : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint (copyPalette C) := by
    intro a _ b _ hne
    exact copyPalettes_disjoint C hne
  have hU := Finset.card_biUnion (s:= (Finset.univ : Finset I)) hpair
  have hle := Finset.card_le_univ ((Finset.univ : Finset I).biUnion (copyPalette C))
  rw [hU,Fintype.card_fin] at hle
  have hle' := hle.trans_eq (chi_copyJoin (I:=I) P)
  apply le_antisymm _ (hl i)
  by_contra hn
  have hsum (s : Finset I) : (∑ _j∈s,chi P) ≤ ∑ j∈s,(copyPalette C j).card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj]
      exact Nat.add_le_add (hl j) ih
  let S := (Finset.univ : Finset I).erase i
  have hi : i ∉ S := Finset.notMem_erase _ _
  have hU' : insert i S = (Finset.univ : Finset I) := Finset.insert_erase (Finset.mem_univ _)
  have hsmall := hsum S
  have hstrict : chi P < (copyPalette C i).card := Nat.lt_of_not_ge hn
  have hs : (∑ j ∈ (Finset.univ : Finset I), chi P) <
      ∑ j ∈ (Finset.univ : Finset I),(copyPalette C j).card := by
    rw [←hU',Finset.sum_insert hi,Finset.sum_insert hi]
    omega
  simp at hs
  omega

/-- Every bit part admits a class in an optimum of the intact copy:
delete a vertex in that part and restore it alone in a new color.
This is not an additional assumption on BitProperty. -/
theorem intact_bit_has_class {W : Type*} [Finite W] {P : SimpleGraph W} {β : W→Bool}
    (h : BitProperty P β) (i : Bool) :
    ∃ C : P.Coloring (Fin (chi P)), Served C (bitNeighborhood β i) := by
  classical
  obtain ⟨z,hz⟩ := h.2.1 i
  obtain ⟨C,v,hv⟩ := h.2.2.2 i z hz
  let Cp := restoreOne P z C
  let e : (Fin (chi (deleteVertices P {z})) ⊕ Fin 1) ≃ Fin (chi P) :=
    Fintype.equivFinOfCardEq (by simpa using h.1.2 z)
  let D := P.recolorOfEquiv e Cp
  refine ⟨D,z,?_⟩
  intro w he
  have hc : Cp w=Cp z := e.injective he
  by_cases hw : w=z
  · simpa [hw] using hz
  · change (if h : w=z then Sum.inr (0 : Fin 1)
        else Sum.inl (C ⟨w, by simpa using h⟩)) =
      (if h : z=z then Sum.inr (0 : Fin 1)
        else Sum.inl (C ⟨z, by simp at h⟩)) at hc
    rw [dite_eq_right hw,dite_eq_left rfl] at hc
    cases hc

/-- Actual bit slot type, with a separate coordinate for every group bit. -/
abbrev Slots {b : ℕ} (width : Fin b→ℕ) (extra : ℕ) :=
  (Σ g : Fin b,Fin (width g)) ⊕ Fin extra

/-- The old joined factors: F, all prescribed bit copies P, and an optional
additional joined factor H. The latter is connected completely to every
new product vertex. Surplus copies of P are represented by the right slots. -/
abbrev OldVertices (V W E : Type*) {b : ℕ} (width : Fin b→ℕ) (extra : ℕ) :=
  V ⊕ ((Slots width extra×W) ⊕ E)

def productBase {V W E : Type*} {b : ℕ} (width : Fin b→ℕ) (extra : ℕ)
    (F : SimpleGraph V) (P : SimpleGraph W) (H : SimpleGraph E) :
    SimpleGraph (OldVertices V W E width extra) :=
  join F (join (copyJoin (I:=Slots width extra) P) H)

/-- A valid product choice is kept as a vertex, not collapsed by label. -/
abbrev ProductVertex {L : Type*} {b ell : ℕ} {width : Fin b→ℕ}
    (S : ReportSystem L b ell width) := {p : Product b width // Valid S p}

noncomputable instance productFinite (b : ℕ) (width : Fin b→ℕ) :
    Finite (Product b width) := by
  let f : Product b width → ((Σ g : Fin b,Word (width g)) × (∀ g,Box (width g))) :=
    fun p => (⟨p.group,p.point⟩,p.factors)
  apply Finite.of_injective f
  intro p q e
  rcases p with ⟨g,w,F⟩
  rcases q with ⟨h,u,G⟩
  simp [f] at e
  obtain ⟨⟨eg,ep⟩,ef⟩ := e
  subst h
  have ew : w=u := eq_of_heq ep
  subst u
  subst G
  rfl

/-- Neighbors in F are exactly the complement of the request. In a fixed
bit copy the neighbors are exactly that part, and in every free, surplus,
or extra factor every vertex is a neighbor. -/
def productNeighbors {V W E L : Type*} {b ell : ℕ} {width : Fin b→ℕ}
    (S : ReportSystem L b ell width) (Q : L→Set V) (β : W→Bool) (extra : ℕ)
    (p : ProductVertex S) : Set (OldVertices V W E width extra) :=
  Set.ofPred (fun x : OldVertices V W E width extra => match x with
    | Sum.inl v => v∉Q (label S p.val)
    | Sum.inr (Sum.inl (Sum.inl ⟨g,k⟩,x)) =>
        (p.val.factors g k = none) ∨ p.val.factors g k=some (β x)
    | Sum.inr (Sum.inl (Sum.inr _,_)) => True
    | Sum.inr (Sum.inr _) => True)

def realizedGraph {V W E L : Type*} {b ell : ℕ} {width : Fin b→ℕ}
    (S : ReportSystem L b ell width) (Q : L→Set V) (β : W→Bool) (extra : ℕ)
    (F : SimpleGraph V) (P : SimpleGraph W) (H : SimpleGraph E) :
    SimpleGraph (OldVertices V W E width extra ⊕ ProductVertex S) :=
  extensionGraph (productBase width extra F P H)
    (productNeighbors (E:=E) S Q β extra)

theorem product_has_neighbor {V W E L : Type*} {b ell : ℕ} {width : Fin b→ℕ}
    (S : ReportSystem L b ell width) (Q : L→Set V) (β : W→Bool) (extra : ℕ)
    (proper : ∀ l,(Q l)ᶜ.Nonempty) (p : ProductVertex S) :
    (productNeighbors (E:=E) S Q β extra p).Nonempty := by
  obtain ⟨v,hv⟩ := proper (label S p.val)
  refine ⟨Sum.inl v,?_⟩
  change v∉Q (label S p.val)
  exact hv

/-- A disagreeing bit witnesses a part disjoint from the product's
neighborhood in that literal copy. -/
theorem inactive_bit_nonadjacent {V W E L : Type*} {b ell : ℕ} {width : Fin b→ℕ}
    (S : ReportSystem L b ell width) (Q : L→Set V) (β : W→Bool) (extra : ℕ)
    (p : ProductVertex S) (w : ∀ g,Word (width g)) (hp : ¬ Active p.val w) :
    ∃ (g : Fin b) (k : Fin (width g)), ∀ x : W, β x=w g k →
      (Sum.inr (Sum.inl (Sum.inl ⟨g,k⟩,x)) : OldVertices V W E width extra)∉
        productNeighbors S Q β extra p := by
  obtain ⟨g,k,v,hfix,hne⟩ := inactive_disagreement p.val w hp
  refine ⟨g,k,?_⟩
  intro x hx
  change ¬(p.val.factors g k=none ∨ p.val.factors g k=some (β x))
  rw [hfix,hx]
  rintro (h|h)
  · cases h
  · exact hne (Option.some.inj h).symm

/-- All active vertices see the chosen type of every bit copy, including
free slots; surplus and additional factors are seen completely. -/
theorem active_bit_adjacent {V W E L : Type*} {b ell : ℕ} {width : Fin b→ℕ}
    (S : ReportSystem L b ell width) (Q : L→Set V) (β : W→Bool) (extra : ℕ)
    (p : ProductVertex S) (w : ∀ g,Word (width g)) (hp : Active p.val w)
    (g : Fin b) (k : Fin (width g)) (x : W) (hx : β x=w g k) :
    (Sum.inr (Sum.inl (Sum.inl ⟨g,k⟩,x)) : OldVertices V W E width extra)∈
        productNeighbors S Q β extra p := by
  change p.val.factors g k=none ∨ p.val.factors g k=some (β x)
  cases h : p.val.factors g k with
  | none => exact Or.inl rfl
  | some v =>
    have hv := hp g k v h
    exact Or.inr (congrArg some (hv.symm.trans hx.symm))

end DoubleCritical.ProductIsolation
