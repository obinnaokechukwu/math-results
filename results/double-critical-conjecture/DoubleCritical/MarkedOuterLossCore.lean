module

public import DoubleCritical.CopyJoinLoss
public import DoubleCritical.MarkedJoinPreservation
public import DoubleCritical.StableExtensionSaturation
public import Mathlib.Logic.Equiv.Set
import Lean.Elab.Tactic.Omega

/-! The marked loss is unchanged in a designated copy of a join.
In a stable extension with one extra color, strict targets gain one
and saturated targets cannot gain beyond the induced chromatic number. -/

@[expose] public section
namespace DoubleCritical

open ProductIsolation

universe u v w z
variable {I : Type u} {V : Type v} {M : Type w} {A : Type z}

def copyMark (i : I) (e : M ↪ V) : M ↪ I×V :=
  ⟨fun x => (i,e x),fun _ _ h => e.injective (congrArg Prod.snd h)⟩

def copyVertexMark (i : I) : V ↪ I×V := copyMark i (Function.Embedding.refl V)

theorem copyMark_image (i : I) (e : M ↪ V) (X : Set M) :
    copyMark i e '' X = copyVertexMark i '' (e '' X) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨e x,⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,rfl⟩

noncomputable def induceEmbeddingIso {G : SimpleGraph M} {J : SimpleGraph V}
    (e : M ↪ V) (he : ∀ x y,G.Adj x y ↔ J.Adj (e x) (e y)) (X : Set M) :
    G.induce X ≃g J.induce (e '' X) where
  toEquiv := Equiv.Set.image e X e.injective
  map_rel_iff' := by
    intro x y
    exact (he x.val y.val).symm

theorem splitCopy_image_set [DecidableEq I] (J : SimpleGraph V) (i : I) (X : Set V) :
    splitCopyIso J i '' (copyVertexMark i '' X) = joinVertexSet X ∅ := by
  ext z
  constructor
  · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
    change splitCopyIso J i (i,x) ∈ joinVertexSet X _
    rw [splitCopyIso_left]
    exact hx
  · cases z with
    | inl x =>
      intro hx
      exact ⟨(i,x),⟨x,hx,rfl⟩,splitCopyIso_left J i x⟩
    | inr y =>
      exact False.elim

theorem copyJoin_loss_set [Fintype I] [Fintype V] (J : SimpleGraph V)
    (i : I) (X : Set V) :
    loss (copyJoin J) (copyVertexMark i '' X)=loss J X := by
  classical
  let e := splitCopyIso J i
  have h := chi_congr (deleteIso e (copyVertexMark i '' X))
  rw [show e '' (copyVertexMark i '' X) = joinVertexSet X ∅ from splitCopy_image_set J i X,
    chi_delete_join,chi_delete_empty] at h
  have hJ := chi_congr e
  rw [chi_join] at hJ
  unfold loss
  omega

theorem copyJoin_marked_profile [Fintype I] [Fintype V]
    (G : SimpleGraph M) (J : SimpleGraph V) (i : I) (e : M↪V)
    (r : Set M→ℕ) (h : MarkedProfile G J e r) :
    MarkedProfile G (copyJoin J) (copyMark i e) r := by
  refine ⟨?_,?_⟩
  · intro x y
    change G.Adj x y ↔ (i≠i ∨ J.Adj (e x) (e y))
    simpa using h.1 x y
  · intro X
    rw [copyMark_image,copyJoin_loss_set]
    exact h.2 X

def extensionMark (e : M↪V) : M↪(V⊕A) := e.trans Function.Embedding.inl

theorem extensionMark_image (e : M↪V) (X : Set M) :
    extensionMark (A:=A) e '' X=joinVertexSet (e '' X) (∅ : Set A) :=
  mark_in_join_image e X

theorem extension_marked_min_profile [Finite M] [Finite V] [Finite A]
    (G : SimpleGraph M) (J : SimpleGraph V) (N : A→Set V) (e : M↪V)
    (r : Set M→ℕ) (h : MarkedProfile G J e r)
    (hextra : chi (extensionGraph J N)=chi J+1)
    (hdef : ∀ X : Set M,r X<chi (G.induce X) →
      loss (extensionGraph J N) (extensionMark (A:=A) e '' X)=r X+1) :
    MarkedProfile G (extensionGraph J N) (extensionMark (A:=A) e)
      (fun X => min (r X+1) (chi (G.induce X))) := by
  refine ⟨h.1,?_⟩
  intro X
  change loss (extensionGraph J N) (extensionMark (A:=A) e '' X) = min (r X+1) (chi (G.induce X))
  have hold := h.2 X
  have hchi := chi_congr (induceEmbeddingIso e h.1 X)
  have hr := loss_le_chi J (e '' X)
  rw [hold,← hchi] at hr
  by_cases hs : r X<chi (G.induce X)
  · rw [hdef X hs,min_eq_left (by omega)]
  · have hs' : loss J (e '' X)=chi (J.induce (e '' X)) := by omega
    rw [extensionMark_image,stable_extension_loss_saturated J N (e '' X) hextra hs',hold]
    rw [min_eq_right (show chi (G.induce X)≤r X+1 from by omega)]
    omega

end DoubleCritical
