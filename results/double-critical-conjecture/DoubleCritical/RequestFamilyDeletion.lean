module

public import DoubleCritical.BitProperty
public import DoubleCritical.DeletionJoin
import Mathlib.Basic.Finite.Sum
import Lean.Elab.Tactic.Omega

/-! Exact deletion-coloring bridge for families of requests in Proposition 9.2. -/
@[expose] public section
namespace DoubleCritical

universe u v
variable {V : Type u} {A : Type v}

def requestDeletionIso (F : SimpleGraph V) (Q : A→Set V)
    (X : Set V) (Y : Set A) :
    deleteVertices (extensionGraph F (fun a => (Q a)ᶜ)) (joinVertexSet X Y) ≃g
      extensionGraph (deleteVertices F X)
        (fun a : (Yᶜ : Set A) => {z : (Xᶜ : Set V) | z.val ∉ Q a.val}) where
  toEquiv := @Equiv.subtypeSum V A (fun z => z ∈ (joinVertexSet X Y)ᶜ)
  map_rel_iff' := by
    rintro ⟨x|x,hx⟩ ⟨y|y,hy⟩
    · rfl
    · rfl
    · rfl
    · rfl

theorem request_deletion_chi_eq_iff [Finite V] [Finite A]
    (F : SimpleGraph V) (Q : A→Set V) (X : Set V) (Y : Set A) :
    chi (deleteVertices (extensionGraph F (fun a => (Q a)ᶜ)) (joinVertexSet X Y)) =
      chi (deleteVertices F X) ↔
      ∃ C : (deleteVertices F X).Coloring (Fin (chi (deleteVertices F X))),
        ∀ a : A, a ∉ Y → ServedAfterDeletion C (Q a) := by
  classical
  let J := deleteVertices F X
  let N : (Yᶜ : Set A) → Set (Xᶜ : Set V) :=
    fun a => {z | z.val ∉ Q a.val}
  let G := extensionGraph J N
  have he : chi (deleteVertices (extensionGraph F (fun a => (Q a)ᶜ))
      (joinVertexSet X Y)) = chi G :=
    chi_congr (requestDeletionIso F Q X Y)
  have hlo : chi J ≤ chi G := by
    apply chi_le_of_hom
    exact ⟨Sum.inl,fun h => h⟩
  rw [he]
  constructor
  · intro hc
    have hcolor : G.Colorable (chi J) := by rw [← hc]; exact colorable_chi _
    obtain ⟨D⟩ := hcolor
    let C : J.Coloring (Fin (chi J)) :=
      SimpleGraph.Coloring.mk (fun z => D (Sum.inl z)) (fun h => D.valid h)
    have hsurj := optimal_surjective J C
    refine ⟨C,?_⟩
    intro a ha
    let b : (Yᶜ : Set A) := ⟨a,ha⟩
    obtain ⟨z,hz⟩ := hsurj (D (Sum.inr b))
    refine ⟨z,?_⟩
    intro w hw
    by_contra hq
    have hadj : G.Adj (Sum.inl w) (Sum.inr b) := hq
    exact D.valid hadj (hw.trans hz)
  · rintro ⟨C,hC⟩
    have hchoose (a : (Yᶜ : Set A)) : ∃ z : (Xᶜ : Set V),
        ∀ w : (Xᶜ : Set V), C w = C z → w.val ∈ Q a.val :=
      hC a.val a.property
    choose z hz using hchoose
    let D : G.Coloring (Fin (chi J)) :=
      SimpleGraph.Coloring.mk (Sum.elim C (fun a => C (z a))) (by
        intro x y hadj heq
        cases x with
        | inl x =>
          cases y with
          | inl y => exact C.valid hadj heq
          | inr a => exact hadj (hz a x heq)
        | inr a =>
          cases y with
          | inl y => exact hadj (hz a y heq.symm)
          | inr b => exact hadj)
    exact le_antisymm ((chi_le_iff_colorable G _).mpr ⟨D⟩) hlo

theorem request_deletion_chi_le_succ [Finite V] [Finite A]
    (F : SimpleGraph V) (Q : A→Set V) (X : Set V) (Y : Set A) :
    chi (deleteVertices (extensionGraph F (fun a => (Q a)ᶜ)) (joinVertexSet X Y)) ≤
      chi (deleteVertices F X)+1 := by
  rw [chi_congr (requestDeletionIso F Q X Y)]
  exact extension_chi_le _ _

theorem request_delete_cross_set (a : A) (z : V) :
    ({(Sum.inr a : V⊕A),Sum.inl z} : Set (V⊕A)) =
      joinVertexSet ({z} : Set V) ({a} : Set A) := by
  ext w
  cases w with
  | inl x => simp [joinVertexSet]
  | inr b => simp [joinVertexSet]

theorem request_delete_old_set (x y : V) :
    ({(Sum.inl x : V⊕A),Sum.inl y} : Set (V⊕A)) =
      joinVertexSet ({x,y} : Set V) (∅ : Set A) := by
  ext w
  cases w with
  | inl z => simp [joinVertexSet]
  | inr b => simp [joinVertexSet]

end DoubleCritical
