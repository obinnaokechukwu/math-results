module

public import DoubleCritical.TernaryFieldFoundation
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

/-! Transport the arbitrary finite marked graph and its exact hereditary
clique family into the ternary word block. The same embedding is used
for vertices, faces, and every deleted marked subset. -/
@[expose] public section
namespace DoubleCritical.SpecialForms

open Function

universe u v

theorem lemma51_dimension_le_ternary_card (d : ℕ) :
    d≤Fintype.card (Fin d→ZMod 3) := by
  rw [Fintype.card_fun,Fintype.card_fin,ternary_card]
  induction d with
  | zero => decide
  | succ n ih =>
    have hp : 0<(3:ℕ)^n := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega

theorem lemma51_mark_embedding {α : Type u} [Fintype α] {h c d : ℕ}
    (hh : Fintype.card α≤h) (hd : 10*h+c+10≤d) :
    Nonempty (α ↪ (Fin d→ZMod 3)) := by
  exact Function.Embedding.nonempty_of_card_le
    (hh.trans ((show h≤d by omega).trans (lemma51_dimension_le_ternary_card d)))

def markFaceEmbedding {α : Type u} {β : Type v} (i : α ↪ β) :
    Finset α ↪ Finset β :=
  ⟨Finset.map i,Finset.map_injective i⟩

variable {α : Type u} {β : Type v}
variable (i : α ↪ β)

theorem mark_faces_card (K : Finset (Finset α)) :
    (K.map (markFaceEmbedding i)).card=K.card := Finset.card_map _

theorem mark_faces_mem_iff (K : Finset (Finset α)) (X : Finset α) :
    X.map i∈K.map (markFaceEmbedding i) ↔ X∈K :=
  Finset.mem_map' (markFaceEmbedding i)

theorem mark_subset_pullback (A : Finset α) (Y : Finset β)
    (hY : Y⊆A.map i) :
    ∃ B : Finset α,B⊆A ∧ B.map i=Y := by
  classical
  let B := A.filter (fun x=>i x∈Y)
  refine ⟨B,Finset.filter_subset _ _,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    exact (Finset.mem_filter.mp hx).2
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp (hY hy)
    exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hy⟩,rfl⟩

theorem mark_faces_hereditary (K : Finset (Finset α))
    (hK : ∀ A∈K,∀ B,B⊆A → B∈K) :
    ∀ A∈K.map (markFaceEmbedding i),∀ Y,Y⊆A → Y∈K.map (markFaceEmbedding i) := by
  intro A hA Y hY
  obtain ⟨X,hX,rfl⟩ := Finset.mem_map.mp hA
  obtain ⟨B,hB,hBY⟩ := mark_subset_pullback i X Y hY
  rw [← hBY]
  exact (mark_faces_mem_iff i K B).mpr (hK X hX B hB)

theorem mark_faces_empty (K : Finset (Finset α)) (he : ∅∈K) :
    ∅∈K.map (markFaceEmbedding i) := by
  have h := (mark_faces_mem_iff i K ∅).mpr he
  simpa only [Finset.map_empty] using h

theorem mark_faces_singleton [Fintype α] (K : Finset (Finset α))
    (hs : ∀ x : α,({x}:Finset α)∈K)
    (y : β) (hy : y∈(Finset.univ : Finset α).map i) :
    ({y}:Finset β)∈K.map (markFaceEmbedding i) := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hy
  have h := (mark_faces_mem_iff i K {x}).mpr (hs x)
  simpa only [Finset.map_singleton] using h

theorem mark_faces_inside [Fintype α] (K : Finset (Finset α)) :
    ∀ A∈K.map (markFaceEmbedding i),A⊆(Finset.univ : Finset α).map i := by
  intro A hA
  obtain ⟨X,_,rfl⟩ := Finset.mem_map.mp hA
  exact Finset.map_subset_map.mpr (Finset.subset_univ X)

theorem mark_graph_adj (G : SimpleGraph α) (x y : α) :
    (G.map i).Adj (i x) (i y) ↔ G.Adj x y := SimpleGraph.map_adj_apply

theorem mark_faces_clique (K : Finset (Finset α)) (G : SimpleGraph α)
    (hK : ∀ A∈K,∀ x∈A,∀ y∈A,x≠y → G.Adj x y) :
    ∀ A∈K.map (markFaceEmbedding i),∀ x∈A,∀ y∈A,x≠y → (G.map i).Adj x y := by
  intro A hA x hx y hy hne
  obtain ⟨X,hX,rfl⟩ := Finset.mem_map.mp hA
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hy
  exact (mark_graph_adj i G z w).mpr (hK X hX z hz w hw (fun h=>hne (congrArg i h)))

variable [DecidableEq α] [DecidableEq β]

/-- Exact pullback of the family loss on every marked subset. The two
suprema are literally the definition of faceLoss, not a new loss. -/
theorem mark_faces_loss (K : Finset (Finset α)) (X : Finset α) :
    ((K.map (markFaceEmbedding i)).filter (fun A=>A⊆X.map i)).sup Finset.card =
      (K.filter (fun A=>A⊆X)).sup Finset.card := by
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro B hB
    obtain ⟨A,hA,rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hB).1
    have hs : A⊆X := Finset.map_subset_map.mp (Finset.mem_filter.mp hB).2
    change (A.map i).card≤_
    rw [Finset.card_map]
    exact Finset.le_sup (f:=Finset.card) (Finset.mem_filter.mpr ⟨hA,hs⟩)
  · apply Finset.sup_le_iff.mpr
    intro A hA
    have hm : A.map i∈(K.map (markFaceEmbedding i)).filter (fun B=>B⊆X.map i) :=
      Finset.mem_filter.mpr ⟨(mark_faces_mem_iff i K A).mpr (Finset.mem_filter.mp hA).1,
        Finset.map_subset_map.mpr (Finset.mem_filter.mp hA).2⟩
    have hc := Finset.le_sup (f:=Finset.card) hm
    rw [Finset.card_map] at hc
    exact hc

end DoubleCritical.SpecialForms
