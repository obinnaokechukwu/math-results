module

public import DoubleCritical.SimultaneousColorAssembly
public import DoubleCritical.ProductDeletion

/-! # Exact local availability from the original extension axioms.
These are the three local coloring choices used in Lemma 2.2:
target-deleted local extension, incident endpoint deletion, and an
intact optimum blocking only a prescribed new vertex. -/

@[expose] public section

namespace DoubleCritical

universe u v
variable {V : Type u} {A : Type v}
variable (J : SimpleGraph V) (N : A→Set V)

theorem target_local_availability [Finite V] [Finite A] (X : Set V)
    (h : chi (deleteVertices (extensionGraph J N) (joinVertexSet X (∅:Set A)))=chi (deleteVertices J X)) :
    ∃ C : (deleteVertices J X).Coloring (Fin (chi (deleteVertices J X))),
      ∀ a : A,∃ k : Fin (chi (deleteVertices J X)),∀ z : (Xᶜ : Set V),
        z.val∈N a → C z≠k := by
  classical
  have : Finite (V ⊕ A) := by
    have := Fintype.ofFinite V
    have := Fintype.ofFinite A
    infer_instance
  have hc : (deleteVertices (extensionGraph J N) (joinVertexSet X (∅:Set A))).Colorable (chi (deleteVertices J X)) := by
    rw [← h]
    exact colorable_chi _
  obtain ⟨D⟩ := hc
  let old (z : (Xᶜ : Set V)) : ((joinVertexSet X (∅:Set A))ᶜ : Set (V⊕A)) := ⟨Sum.inl z.val,z.property⟩
  let new (a : A) : ((joinVertexSet X (∅:Set A))ᶜ : Set (V⊕A)) := ⟨Sum.inr a,by simp [joinVertexSet]⟩
  let C : (deleteVertices J X).Coloring (Fin (chi (deleteVertices J X))) :=
    SimpleGraph.Coloring.mk (fun z=>D (old z)) (fun he=>D.valid he)
  refine ⟨C,?_⟩
  intro a
  exact ⟨D (new a),fun z hz=>D.valid hz⟩

theorem endpoint_local_availability [Finite V] [Finite A] (he : IsExtension J N) (a : A) (z : V) (hz : z∈N a) :
    ∃ C : (deleteVertices J {z}).Coloring (Fin (chi (deleteVertices J {z}))),
      ∀ b : A,b≠a → ∃ k : Fin (chi (deleteVertices J {z})),∀ w : ({z}ᶜ : Set V),
        w.val∈N b → C w≠k := by
  classical
  have : Finite (V ⊕ A) := by
    have := Fintype.ofFinite V
    have := Fintype.ofFinite A
    infer_instance
  have hp := he.2.2.2.2 a z hz
  have hj := he.2.2.1.2 z
  have hx := he.2.2.2.1
  have hq : chi (deleteVertices (extensionGraph J N) {Sum.inr a,Sum.inl z})=
      chi (deleteVertices J {z}) := by omega
  have hc : (deleteVertices (extensionGraph J N) {Sum.inr a,Sum.inl z}).Colorable
      (chi (deleteVertices J {z})) := by rw [← hq]; exact colorable_chi _
  obtain ⟨D⟩ := hc
  let C : (deleteVertices J {z}).Coloring (Fin (chi (deleteVertices J {z}))) :=
    SimpleGraph.Coloring.mk (fun v=>D (extensionOldRetained a z v)) (fun he=>D.valid he)
  refine ⟨C,?_⟩
  intro b hb
  exact ⟨D (extensionNewRetained a z b hb),fun v hv=>D.valid hv⟩

theorem intact_local_availability [Finite V] [Finite A] (he : IsExtension J N) (a : A) :
    ∃ C : J.Coloring (Fin (chi J)),∀ b : A,b≠a→∃ k : Fin (chi J),∀ z : V,z∈N b→C z≠k := by
  classical
  obtain ⟨C,_,hfree⟩ := exists_optimal_blocking_only J N he a
  refine ⟨C,?_⟩
  intro b hb
  by_contra hn
  apply hfree b hb
  intro k
  by_contra hk
  apply hn
  exact ⟨k,fun z hz hcol=>hk ⟨z,hz,hcol⟩⟩

noncomputable def emptyDeletionRelabel [Finite V] :
    Fin (chi J)≃Fin (chi (deleteVertices J ∅)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fin,chi_delete_empty])

noncomputable def emptyDeletionOptimum [Finite V] (C : J.Coloring (Fin (chi J))) :
    (deleteVertices J ∅).Coloring (Fin (chi (deleteVertices J ∅))) :=
    (deleteVertices J ∅).recolorOfEquiv (emptyDeletionRelabel J)
      (SimpleGraph.Coloring.mk (fun x=>C x.val) (fun h he=>C.valid h he))

theorem empty_deletion_available [Finite V] (C : J.Coloring (Fin (chi J))) (a : A)
    (k : Fin (chi J)) (hk : ∀ z,z∈N a→C z≠k) :
    ∀ z : ((∅:Set V)ᶜ : Set V),z.val∈N a →
      emptyDeletionOptimum J C z≠emptyDeletionRelabel J k := by
  intro z hz he
  exact hk z.val hz ((emptyDeletionRelabel J).injective he)

end DoubleCritical
