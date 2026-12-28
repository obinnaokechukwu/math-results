module

public import DoubleCritical.Join
public import Mathlib.Logic.Equiv.Sum

/-! # Deleting vertices from joins
Exact chromatic and loss identities for deleting arbitrary vertex sets in joined
factors (manuscript §1 and proof of Theorem 1.1). -/

@[expose] public section

namespace DoubleCritical

universe u v
variable {V : Type u} {W : Type v}

/-- A vertex set in the join obtained by taking the indicated sets in each factor. -/
def joinVertexSet (X : Set V) (Y : Set W) : Set (V ⊕ W) :=
  {z | match z with
    | Sum.inl x => x ∈ X
    | Sum.inr y => y ∈ Y}

/-- Deleting such a set is literally a join of the two vertex-deleted factors,
up to the natural subtype-of-sum equivalence. -/
def deleteJoinIso (G : SimpleGraph V) (H : SimpleGraph W)
    (X : Set V) (Y : Set W) :
    deleteVertices (join G H) (joinVertexSet X Y) ≃g
      join (deleteVertices G X) (deleteVertices H Y) where
  toEquiv := @Equiv.subtypeSum V W (fun z => z ∈ (joinVertexSet X Y)ᶜ)
  map_rel_iff' := by
    rintro ⟨x | x, hx⟩ ⟨y | y, hy⟩ <;> rfl

theorem chi_delete_join (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (X : Set V) (Y : Set W) :
    chi (deleteVertices (join G H) (joinVertexSet X Y)) =
      chi (deleteVertices G X) + chi (deleteVertices H Y) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite ↥(Xᶜ : Set V)
  let _ := Fintype.ofFinite ↥(Yᶜ : Set W)
  rw [chi_congr (deleteJoinIso G H X Y), chi_join]

theorem loss_join (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (X : Set V) (Y : Set W) :
    loss (join G H) (joinVertexSet X Y) = loss G X + loss H Y := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  have hG := loss_add_deleted_chi G X
  have hH := loss_add_deleted_chi H Y
  have hJ := loss_add_deleted_chi (join G H) (joinVertexSet X Y)
  rw [chi_delete_join, chi_join] at hJ
  omega

theorem chi_delete_empty (G : SimpleGraph V) [Finite V] :
    chi (deleteVertices G ∅) = chi G := by
  have he : (∅ : Set V)ᶜ = Set.univ := by
    ext x
    change (¬ x ∈ (∅ : Set V)) ↔ x ∈ (Set.univ : Set V)
    simp
  rw [deleteVertices, he]
  exact chi_congr (G.induceUnivIso)

theorem chi_delete_univ (G : SimpleGraph V) [Finite V] :
    chi (deleteVertices G Set.univ) = 0 := by
  let _ : IsEmpty (Set.univᶜ : Set V) := ⟨fun x => x.property (Set.mem_univ _)⟩
  exact chi_empty (deleteVertices G Set.univ)

theorem chi_delete_join_pair_left (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (x y : V) :
    chi (deleteVertices (join G H) {(Sum.inl x : V ⊕ W), Sum.inl y}) =
      chi (deleteVertices G {x, y}) + chi H := by
  have hset : ({Sum.inl x, Sum.inl y} : Set (V ⊕ W)) =
      joinVertexSet {x, y} ∅ := by
    ext z
    cases z <;> simp [joinVertexSet]
  rw [hset, chi_delete_join, chi_delete_empty]

theorem chi_delete_join_pair_right (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (x y : W) :
    chi (deleteVertices (join G H) {(Sum.inr x : V ⊕ W), Sum.inr y}) =
      chi G + chi (deleteVertices H {x, y}) := by
  have hset : ({Sum.inr x, Sum.inr y} : Set (V ⊕ W)) =
      joinVertexSet ∅ {x, y} := by
    ext z
    cases z <;> simp [joinVertexSet]
  rw [hset, chi_delete_join, chi_delete_empty]

theorem chi_delete_join_pair_cross (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (x : V) (y : W) :
    chi (deleteVertices (join G H) {(Sum.inl x : V ⊕ W), Sum.inr y}) =
      chi (deleteVertices G {x}) + chi (deleteVertices H {y}) := by
  have hset : ({Sum.inl x, Sum.inr y} : Set (V ⊕ W)) =
      joinVertexSet {x} {y} := by
    ext z
    cases z <;> simp [joinVertexSet]
  rw [hset, chi_delete_join]

theorem chi_delete_join_singleton_left (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (x : V) :
    chi (deleteVertices (join G H) {(Sum.inl x : V ⊕ W)}) =
      chi (deleteVertices G {x}) + chi H := by
  have hset : ({Sum.inl x} : Set (V ⊕ W)) = joinVertexSet {x} ∅ := by
    ext z
    cases z <;> simp [joinVertexSet]
  rw [hset, chi_delete_join, chi_delete_empty]

theorem chi_delete_join_singleton_right (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (x : W) :
    chi (deleteVertices (join G H) {(Sum.inr x : V ⊕ W)}) =
      chi G + chi (deleteVertices H {x}) := by
  have hset : ({Sum.inr x} : Set (V ⊕ W)) = joinVertexSet ∅ {x} := by
    ext z
    cases z <;> simp [joinVertexSet]
  rw [hset, chi_delete_join, chi_delete_empty]

/-- Complete join iff both factors complete. -/
theorem join_complete_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    join G H = ⊤ ↔ G = ⊤ ∧ H = ⊤ := by
  constructor
  · intro h
    constructor
    · ext x y
      have h' := congrArg (fun J : SimpleGraph (V ⊕ W) => J.Adj (Sum.inl x) (Sum.inl y)) h
      simpa using Iff.of_eq h'
    · ext x y
      have h' := congrArg (fun J : SimpleGraph (V ⊕ W) => J.Adj (Sum.inr x) (Sum.inr y)) h
      simpa using Iff.of_eq h'
  · rintro ⟨rfl, rfl⟩
    ext x y
    cases x <;> cases y <;> simp [join]

end DoubleCritical
