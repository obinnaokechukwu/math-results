module

public import DoubleCritical.Join
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Exact neighbor-count transport under joins, independent of the
probability and extension construction. -/

@[expose] public section
namespace DoubleCritical
universe u v
variable {V : Type u} {W : Type v}
variable [Fintype V] [Fintype W]

theorem join_neighbor_count_left (G : SimpleGraph V) (H : SimpleGraph W) (x : V) :
    ((join G H).neighborSet (Sum.inl x)).ncard =
      (G.neighborSet x).ncard + Fintype.card W := by
  classical
  let S := (G.neighborFinset x).map (Function.Embedding.inl : V ↪ V ⊕ W)
  let T := (Finset.univ : Finset W).map (Function.Embedding.inr : W ↪ V ⊕ W)
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hz
    obtain ⟨w,_,hw⟩ := Finset.mem_map.mp ht
    have hfalse : (Sum.inl y : V ⊕ W) = Sum.inr w := hy.trans hw.symm
    exact Sum.inl_ne_inr hfalse
  have he : (join G H).neighborFinset (Sum.inl x)=S∪T := by
    ext z
    constructor
    · intro hz
      have ha := (SimpleGraph.mem_neighborFinset (join G H) (Sum.inl x) z).mp hz
      cases z with
      | inl y =>
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr
          ⟨y,(SimpleGraph.mem_neighborFinset G x y).mpr ((join_adj_inl G H x y).mp ha),rfl⟩))
      | inr y =>
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨y,Finset.mem_univ _,rfl⟩))
    · intro hz
      rcases Finset.mem_union.mp hz with hy|hy
      · obtain ⟨y,hyN,heq⟩ := Finset.mem_map.mp hy
        have ha := (SimpleGraph.mem_neighborFinset G x y).mp hyN
        subst z
        exact (SimpleGraph.mem_neighborFinset (join G H) (Sum.inl x) (Sum.inl y)).mpr
          ((join_adj_inl G H x y).mpr ha)
      · obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hy
        exact (SimpleGraph.mem_neighborFinset (join G H) (Sum.inl x) (Sum.inr y)).mpr
          (join_adj_cross G H x y)
  calc
    _ = ((join G H).neighborFinset (Sum.inl x)).card := by
      rw [SimpleGraph.ncard_neighborSet,SimpleGraph.card_neighborFinset_eq_degree]
    _ = (G.neighborFinset x).card + Fintype.card W := by
      rw [he,Finset.card_union_of_disjoint hd]
      simp only [S,T,Finset.card_map,Finset.card_univ]
    _ = _ := by rw [SimpleGraph.ncard_neighborSet,SimpleGraph.card_neighborFinset_eq_degree]

theorem join_neighbor_count_right (G : SimpleGraph V) (H : SimpleGraph W) (x : W) :
    ((join G H).neighborSet (Sum.inr x)).ncard =
      (H.neighborSet x).ncard + Fintype.card V := by
  classical
  let S := (H.neighborFinset x).map (Function.Embedding.inr : W ↪ V ⊕ W)
  let T := (Finset.univ : Finset V).map (Function.Embedding.inl : V ↪ V ⊕ W)
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hz
    obtain ⟨w,_,hw⟩ := Finset.mem_map.mp ht
    have hfalse : (Sum.inr y : V ⊕ W) = Sum.inl w := hy.trans hw.symm
    exact Sum.inr_ne_inl hfalse
  have he : (join G H).neighborFinset (Sum.inr x)=S∪T := by
    ext z
    constructor
    · intro hz
      have ha := (SimpleGraph.mem_neighborFinset (join G H) (Sum.inr x) z).mp hz
      cases z with
      | inr y =>
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr
          ⟨y,(SimpleGraph.mem_neighborFinset H x y).mpr ((join_adj_inr G H x y).mp ha),rfl⟩))
      | inl y =>
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨y,Finset.mem_univ _,rfl⟩))
    · intro hz
      rcases Finset.mem_union.mp hz with hy|hy
      · obtain ⟨y,hyN,heq⟩ := Finset.mem_map.mp hy
        have ha := (SimpleGraph.mem_neighborFinset H x y).mp hyN
        subst z
        exact (SimpleGraph.mem_neighborFinset (join G H) (Sum.inr x) (Sum.inr y)).mpr
          ((join_adj_inr G H x y).mpr ha)
      · obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hy
        exact (SimpleGraph.mem_neighborFinset (join G H) (Sum.inr x) (Sum.inl y)).mpr
          (join_adj_cross_rev G H y x)
  calc
    _ = ((join G H).neighborFinset (Sum.inr x)).card := by
      rw [SimpleGraph.ncard_neighborSet,SimpleGraph.card_neighborFinset_eq_degree]
    _ = (H.neighborFinset x).card + Fintype.card V := by
      rw [he,Finset.card_union_of_disjoint hd]
      simp only [S,T,Finset.card_map,Finset.card_univ]
    _ = _ := by rw [SimpleGraph.ncard_neighborSet,SimpleGraph.card_neighborFinset_eq_degree]

theorem chi_le_vertex_card (G : SimpleGraph V) : chi G ≤ Fintype.card V := by
  let C : G.Coloring V := SimpleGraph.Coloring.mk id (fun h he => G.ne_of_adj h he)
  exact chi_le_of_coloring G C

/-- The exact χ+1 degree margin is preserved by a binary join of two
graphs satisfying it; this remains true without any minor assumption. -/
theorem degree_margin_join (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : ∀ x : V,chi G+1≤(G.neighborSet x).ncard)
    (hH : ∀ x : W,chi H+1≤(H.neighborSet x).ncard) :
    ∀ x : V ⊕ W,chi (join G H)+1≤((join G H).neighborSet x).ncard := by
  intro x
  rw [chi_join]
  cases x with
  | inl x =>
    rw [join_neighbor_count_left]
    have hl := hG x
    have hr := chi_le_vertex_card H
    omega
  | inr x =>
    rw [join_neighbor_count_right]
    have hl := hH x
    have hr := chi_le_vertex_card G
    omega

end DoubleCritical
