module

public import DoubleCritical.Join
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Equiv.Set

/-! Finite chromatic interpolation and the sufficient split criterion
from manuscript Section 8.1. No double-critical premise needed. -/

@[expose] public section
namespace DoubleCritical

universe u
variable {V : Type u} [Finite V]

theorem chi_induce_insert_le (G : SimpleGraph V) (X : Set V) (x : V) :
    chi (G.induce (insert x X)) ≤ chi (G.induce X) + 1 := by
  let z : ↥(insert x X : Set V) := ⟨x,Set.mem_insert _ _⟩
  let H := G.induce (insert x X)
  have h : chi H ≤ chi (deleteVertices H {z})+1 :=
    chi_delete_singleton_bound H z
  have hh : chi (deleteVertices H {z}) ≤ chi (G.induce X) := by
    apply chi_le_of_hom
    refine ⟨fun y => ⟨y.val.val,?_⟩, fun hadj => hadj⟩
    rcases Set.mem_insert_iff.mp y.val.property with hy|hy
    · have hz : y.val=z := Subtype.ext hy
      exact (y.property (Set.mem_singleton_iff.mpr hz)).elim
    · exact hy
  exact h.trans (Nat.add_le_add_right hh 1)

/-- Every integer between zero and the actual induced chromatic number
is attained by a subset. The subset is selected from a finite deletion chain. -/
theorem chi_induce_intermediate (G : SimpleGraph V) (B : Set V)
    (n : ℕ) (hn : n≤chi (G.induce B)) :
    ∃ Y : Set V,Y⊆B ∧ chi (G.induce Y)=n := by
  classical
  have hf : ∀ S : Finset V,∀ t : ℕ,t≤chi (G.induce (S : Set V)) →
      ∃ Y : Set V,Y⊆(S : Set V) ∧ chi (G.induce Y)=t := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro t ht
      let Y : Set V := ((∅ : Finset V) : Set V)
      let : IsEmpty Y := ⟨fun v => Finset.notMem_empty _ v.property⟩
      have hz : chi (G.induce Y)=0 := chi_empty _
      have ht' : t≤chi (G.induce Y) := ht
      exact ⟨Y,Set.Subset.rfl,by omega⟩
    | @insert x S _hx ih =>
      intro t ht
      by_cases h : t≤chi (G.induce (S : Set V))
      · obtain ⟨Y,hY,hc⟩:=ih t h
        exact ⟨Y,fun y hy => Finset.mem_insert_of_mem (hY hy),hc⟩
      · have hb : chi (G.induce ((insert x S : Finset V) : Set V)) ≤
            chi (G.induce (S : Set V))+1 := by
          rw [Finset.coe_insert]
          exact chi_induce_insert_le G (S : Set V) x
        exact ⟨((insert x S : Finset V) : Set V),Set.Subset.rfl,by omega⟩
  let S := (Set.toFinite B).toFinset
  have hS : (S : Set V)=B := (Set.toFinite B).coe_toFinset
  have hn' : n≤chi (G.induce (S : Set V)) := by rw [hS]; exact hn
  obtain ⟨Y,hY,hc⟩:=hf S n hn'
  exact ⟨Y,hS ▸ hY,hc⟩

/-- Section 8.1 sufficient criterion. C is chromatic-deficient relative
to its own induced chromatic number, and is completely joined to B.
For every permitted a there is an actual vertex split into parts requiring
at least a and chi G + 1 - a colors. -/
theorem lemma81_loss_join_split (G : SimpleGraph V) (C B : Set V)
    (hdis : Disjoint C B)
    (hjoin : ∀ x∈C,∀ y∈B,G.Adj x y)
    (hloss : loss G C < chi (G.induce C))
    (a : ℕ) (ha : chi (G.induce C)≤a)
    (hb : a≤chi (G.induce C)+chi (G.induce B)) :
    ∃ X : Set V,a≤chi (G.induce X) ∧
      chi G+1-a≤chi (G.induce Xᶜ) := by
  have hn : a-chi (G.induce C)≤chi (G.induce B) := by omega
  obtain ⟨Y,hY,hcy⟩:=chi_induce_intermediate G B _ hn
  classical
  let X := C∪Y
  have hCY : Disjoint C Y := Set.disjoint_left.mpr
    (fun x hx hy => Set.disjoint_left.mp hdis hx (hY hy))
  let f : join (G.induce C) (G.induce Y) ≃g G.induce X := {
    toEquiv := (Equiv.Set.union hCY).symm
    map_rel_iff' := by
      intro x y
      cases x with
      | inl x =>
        cases y with
        | inl y => rfl
        | inr y => exact ⟨fun _ => True.intro,fun _ => hjoin x.val x.property y.val (hY y.property)⟩
      | inr x =>
        cases y with
        | inl y => exact ⟨fun _ => True.intro,fun _ => G.adj_symm (hjoin y.val y.property x.val (hY x.property))⟩
        | inr y => rfl }
  let : Finite (↥C ⊕ ↥Y) := Finite.of_injective f.toEquiv f.toEquiv.injective
  have hj := chi_congr f
  rw [chi_join] at hj
  have hleft : a≤chi (G.induce X) := by omega
  let D := deleteVertices G C
  let Z : Set ↥(Cᶜ : Set V) := (Subtype.val : ↥(Cᶜ : Set V) → V) ⁻¹' Y
  have hz : chi (D.induce Z)≤chi (G.induce Y) := by
    apply chi_le_of_hom
    exact ⟨fun z => ⟨z.val.val,show z.val.val∈Y from z.property⟩,fun hadj => hadj⟩
  have hz' : chi (deleteVertices D Z)≤chi (G.induce Xᶜ) := by
    apply chi_le_of_hom
    refine ⟨fun z => ⟨z.val.val,?_⟩,fun hadj => hadj⟩
    intro h
    rcases h with hC|hY
    · exact z.val.property hC
    · exact z.property (show z.val∈Z from hY)
  have hpart := chi_partition_le D Z
  have hC := loss_add_deleted_chi G C
  exact ⟨X,hleft,by
    change loss G C+chi D=chi G at hC
    omega⟩

end DoubleCritical
