module

public import DoubleCritical.Extension
public import DoubleCritical.Relabel

/-! §7 transport of a local extension on an explicitly reindexed old
joined graph onto the common base J. Added vertices retain their exact
identities. Neither extension criticality nor target cost is assumed
to survive without proving it. -/
@[expose] public section
namespace DoubleCritical

universe u v w
variable {V : Type u} {W : Type v} {A : Type w}
variable {J : SimpleGraph V} {K : SimpleGraph W}

def transportNeighborhood (e : J ≃g K) (N : A→Set V) (a : A) : Set W :=
  e '' N a

theorem transportNeighborhood_mem (e : J ≃g K) (N : A→Set V)
    (a : A) (x : V) :
    e x ∈ transportNeighborhood e N a ↔ x ∈ N a := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact (e.toEquiv.injective he) ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

def extensionTransportIso (e : J ≃g K) (N : A→Set V) :
    extensionGraph J N ≃g extensionGraph K (transportNeighborhood e N) where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl A)
  map_rel_iff' := by
    rintro (x|a) (y|b)
    · exact e.map_adj_iff
    · exact transportNeighborhood_mem e N b x
    · exact transportNeighborhood_mem e N a y
    · rfl

theorem vertexCritical_transport [Finite V] [Finite W] (e : J ≃g K)
    (h : VertexCritical J) : VertexCritical K := by
  obtain ⟨x⟩ := h.1
  refine ⟨⟨e x⟩,?_⟩
  intro y
  obtain ⟨z,rfl⟩ := e.toEquiv.surjective y
  have he := chi_congr (deleteIso e ({z}:Set V))
  rw [Set.image_singleton] at he
  change chi (deleteVertices K {e z}) + 1 = chi K
  rw [← he,← chi_congr e]
  exact h.2 z

theorem isExtension_transport [Finite V] [Finite W] [Finite A]
    (e : J ≃g K) (N : A→Set V) (h : IsExtension J N) :
    IsExtension K (transportNeighborhood e N) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite A
  let E := extensionTransportIso e N
  have hc := chi_congr E
  refine ⟨h.1,?_,vertexCritical_transport e h.2.2.1,?_,?_⟩
  · intro a
    obtain ⟨x,hx⟩ := h.2.1 a
    exact ⟨e x,⟨x,hx,rfl⟩⟩
  · rw [← hc,← chi_congr e]
    exact h.2.2.2.1
  · intro a y hy
    obtain ⟨x,rfl⟩ := e.toEquiv.surjective y
    have hx := (transportNeighborhood_mem e N a x).mp hy
    have he := chi_delete_pair_congr E (Sum.inr a) (Sum.inl x)
    change chi (deleteVertices (extensionGraph J N) {Sum.inr a,Sum.inl x}) =
      chi (deleteVertices (extensionGraph K (transportNeighborhood e N)) {Sum.inr a,Sum.inl (e x)}) at he
    change chi (deleteVertices (extensionGraph K (transportNeighborhood e N)) {Sum.inr a,Sum.inl (e x)}) + 2 =
      chi (extensionGraph K (transportNeighborhood e N))
    rw [← he,← hc]
    exact h.2.2.2.2 a x hx

theorem extensionTransport_image_target (e : J ≃g K) (N : A→Set V) (X : Set V) :
    extensionTransportIso e N '' joinVertexSet X (∅:Set A) =
      joinVertexSet (e '' X) (∅:Set A) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    cases x with
    | inl x => exact ⟨x,hx,rfl⟩
    | inr a => exact False.elim hx
  · cases z with
    | inl y =>
      rintro ⟨x,hx,rfl⟩
      exact ⟨Sum.inl x,hx,rfl⟩
    | inr a =>
      intro ha
      exact False.elim ha

theorem target_cost_transport [Finite V] [Finite W] [Finite A]
    (e : J ≃g K) (N : A→Set V) (X : Set V)
    (h : chi (deleteVertices (extensionGraph J N) (joinVertexSet X (∅:Set A))) =
      chi (deleteVertices J X)) :
    chi (deleteVertices (extensionGraph K (transportNeighborhood e N))
      (joinVertexSet (e '' X) (∅:Set A))) =
      chi (deleteVertices K (e '' X)) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite A
  have he := chi_congr (deleteIso (extensionTransportIso e N) (joinVertexSet X (∅:Set A)))
  rw [extensionTransport_image_target] at he
  rw [← he,h]
  exact chi_congr (deleteIso e X)

end DoubleCritical
