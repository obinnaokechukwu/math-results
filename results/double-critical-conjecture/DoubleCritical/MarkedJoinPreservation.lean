module

public import DoubleCritical.DeletionJoin

/-! # §7.2 preserve the marked profile in arbitrary additional joins.
The original marked embedding is retained in the left factor. Its
induced edges and every deletion loss survive a join with any finite
factor because chromatic numbers add before and after deletion. This
keeps the exact universality profile, not only the chromatic number. -/

@[expose] public section
namespace DoubleCritical

universe u v w
variable {L : Type u} {V : Type v} {W : Type w}
variable [Finite V] [Finite W]

/-- A prescribed marked deletion profile, indexed by every subset of the
original finite graph. The concrete desired value is supplied by the
chosen clique family and induced marked subgraph in the final theorem. -/
def MarkedProfile (H : SimpleGraph L) (G : SimpleGraph V)
    (e : L↪V) (r : Set L→ℕ) : Prop :=
  (∀ x y,H.Adj x y ↔ G.Adj (e x) (e y)) ∧
    ∀ X : Set L,loss G (e '' X)=r X

def markInJoin (e : L↪V) : L↪(V⊕W) := e.trans Function.Embedding.inl

omit [Finite V] [Finite W] in
theorem mark_in_join_image (e : L↪V) (X : Set L) :
    markInJoin (W:=W) e '' X=joinVertexSet (e '' X) (∅:Set W) := by
  ext z
  cases z with
  | inl v =>
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,Sum.inl.inj he⟩
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,congrArg Sum.inl he⟩
  | inr w =>
    constructor
    · rintro ⟨x,hx,he⟩
      cases he
    · exact False.elim

theorem loss_join_marked_left (G : SimpleGraph V) (K : SimpleGraph W)
    (e : L↪V) (X : Set L) :
    loss (join G K) (markInJoin (W:=W) e '' X)=loss G (e '' X) := by
  rw [mark_in_join_image,loss_join]
  have h0 : loss K (∅:Set W)=0 := by rw [loss,chi_delete_empty,Nat.sub_self]
  rw [h0,Nat.add_zero]

theorem marked_profile_join_left (H : SimpleGraph L) (G : SimpleGraph V) (K : SimpleGraph W)
    (e : L↪V) (r : Set L→ℕ) (hp : MarkedProfile H G e r) :
    MarkedProfile H (join G K) (markInJoin (W:=W) e) r := by
  refine ⟨hp.1,?_⟩
  intro X
  rw [loss_join_marked_left]
  exact hp.2 X

end DoubleCritical
