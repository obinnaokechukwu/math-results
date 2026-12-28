module

public import DoubleCritical.ProductDeletion
import Lean.Elab.Tactic.Omega
import Mathlib.Basic.Finite.Sum

/-! Saturated old-set loss in a stable extension. The original old
vertices are induced unchanged, and one additional fresh color always
colors every retained added vertex. -/

@[expose] public section
namespace DoubleCritical

universe u v
variable {V : Type u} {A : Type v}

def stableExtensionOldInduceIso (J : SimpleGraph V) (N : A→Set V) (X : Set V) :
    J.induce X ≃g (extensionGraph J N).induce (joinVertexSet X (∅ : Set A)) where
  toEquiv := {
    toFun := fun x => ⟨Sum.inl x.val,x.property⟩
    invFun := fun z => match z with
      | ⟨Sum.inl x,hx⟩ => ⟨x,hx⟩
      | ⟨Sum.inr _,ha⟩ => False.elim ha
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨x|a,hx⟩
      · rfl
      · exact False.elim hx }
  map_rel_iff' := by intro x y; rfl

theorem stable_extension_delete_upper [Finite V] [Finite A]
    (J : SimpleGraph V) (N : A→Set V) (X : Set V) :
    chi (deleteVertices (extensionGraph J N) (joinVertexSet X (∅ : Set A))) ≤
      chi (deleteVertices J X)+1 := by
  obtain ⟨C⟩ := colorable_chi (deleteVertices J X)
  let D : (deleteVertices J X).Coloring (Fin (chi (deleteVertices J X)) ⊕ Fin 1) :=
    SimpleGraph.Coloring.mk (fun x => Sum.inl (C x))
      (fun ha he => C.valid ha (Sum.inl.inj he))
  obtain ⟨E⟩ := ProductIsolation.extend_after_deletion (J:=J) (N:=N) X (∅ : Set A) D
    (fun _ => Sum.inr 0) (by intro a z hz he; exact Sum.inl_ne_inr he)
  simpa only [Fintype.card_sum,Fintype.card_fin] using
    chi_le_of_coloring (deleteVertices (extensionGraph J N) (joinVertexSet X (∅ : Set A))) E

theorem stable_extension_loss_saturated [Finite V] [Finite A]
    (J : SimpleGraph V) (N : A→Set V) (X : Set V)
    (hextra : chi (extensionGraph J N)=chi J+1)
    (hsat : loss J X=chi (J.induce X)) :
    loss (extensionGraph J N) (joinVertexSet X (∅ : Set A))=loss J X := by
  have hu := stable_extension_delete_upper J N X
  have hold := loss_add_deleted_chi J X
  have hnew := loss_add_deleted_chi (extensionGraph J N) (joinVertexSet X (∅ : Set A))
  have hb := loss_le_chi (extensionGraph J N) (joinVertexSet X (∅ : Set A))
  rw [←chi_congr (stableExtensionOldInduceIso J N X)] at hb
  omega

end DoubleCritical
