module

public import DoubleCritical.DeletionJoin

/-! # Vertex and double criticality
Restoring vertices, connectedness of vertex-critical graphs, and the cone
equivalence of manuscript Lemma 1.3. -/

@[expose] public section

namespace DoubleCritical

universe u v
variable {V : Type u} {W : Type v}

/-- Restore y alone after deleting x and y. It needs at most one fresh color
(the graph still omits x). -/
theorem chi_delete_singleton_le_pair (G : SimpleGraph V) [Finite V] (x y : V) :
    chi (deleteVertices G {x}) ≤ chi (deleteVertices G {x, y}) + 1 := by
  classical
  obtain ⟨C⟩ := colorable_chi (deleteVertices G {x, y})
  let col : ({x}ᶜ : Set V) → Fin (chi (deleteVertices G {x, y})) ⊕ Fin 1 :=
    fun a => if h : a.val = y then Sum.inr 0
      else Sum.inl (C ⟨a.val, by
        have ha : a.val ≠ x := fun he => a.property (Set.mem_singleton_iff.mpr he)
        simp [ha, h]⟩)
  let D : (deleteVertices G {x}).Coloring (Fin (chi (deleteVertices G {x, y})) ⊕ Fin 1) :=
    SimpleGraph.Coloring.mk col (by
      intro a b hadj he
      have ha : a.val ≠ x := fun he => a.property (Set.mem_singleton_iff.mpr he)
      have hb : b.val ≠ x := fun he => b.property (Set.mem_singleton_iff.mpr he)
      change G.Adj a.val b.val at hadj
      by_cases hay : a.val = y <;> by_cases hby : b.val = y
      · rw [hay, hby] at hadj
        exact G.irrefl hadj
      · simp [col, hay, hby] at he
      · simp [col, hay, hby] at he
      · apply C.valid (v := ⟨a.val, by simp [ha, hay]⟩)
          (w := ⟨b.val, by simp [hb, hby]⟩) hadj
        exact Sum.inl.inj (by simpa only [col, dite_eq_right hay, dite_eq_right hby] using he))
  simpa using chi_le_of_coloring (deleteVertices G {x}) D

/-- A graph with at least one vertex needs at least one color. -/
theorem chi_pos (G : SimpleGraph V) [Finite V] [Nonempty V] :
    0 < chi G := by
  apply Nat.pos_of_ne_zero
  intro h
  have hc : G.Colorable 0 := h ▸ colorable_chi G
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (SimpleGraph.colorable_zero_iff.mp hc).false v

/-- A connected double-critical graph is vertex-critical. This includes the
single-vertex case, where the edge condition is vacuous but connectivity is not. -/
theorem vertexCritical_of_doubleCritical (G : SimpleGraph V) [Finite V]
    (h : IsDoubleCritical G) : VertexCritical G := by
  refine ⟨h.1.nonempty, ?_⟩
  intro x
  have hlow := chi_delete_singleton_bound G x
  by_cases he : ∃ y : V, y ≠ x
  · obtain ⟨y, hy⟩ := he
    obtain ⟨z, hz⟩ := (h.1 x y).nonempty_neighborSet_left hy.symm
    have hpair := h.2 x z hz
    have hupper := chi_delete_singleton_le_pair G x z
    omega
  · have hall : ∀ y : V, y = x := by
      intro y
      by_contra hy
      exact he ⟨y, hy⟩
    let _ : IsEmpty ({x}ᶜ : Set V) := ⟨fun a =>
      a.property (by simp [hall a.val])⟩
    have hd : chi (deleteVertices G {x}) = 0 := chi_empty _
    let _ : Nonempty V := h.1.nonempty
    have hpos := chi_pos G
    omega

/-- When a partition has no cross-edges, both sides may reuse the same colors. -/
theorem chi_partition_le_max (G : SimpleGraph V) [Finite V] (X : Set V)
    (hcross : ∀ x ∈ X, ∀ y ∉ X, ¬G.Adj x y) :
    chi G ≤ max (chi (G.induce X)) (chi (deleteVertices G X)) := by
  classical
  let n := max (chi (G.induce X)) (chi (deleteVertices G X))
  obtain ⟨CX⟩ := (colorable_chi (G.induce X)).mono (show chi (G.induce X) ≤ n from le_max_left _ _)
  obtain ⟨CY⟩ := (colorable_chi (deleteVertices G X)).mono
    (show chi (deleteVertices G X) ≤ n from le_max_right _ _)
  let col : V → Fin n := fun x => if h : x ∈ X then CX ⟨x, h⟩ else CY ⟨x, h⟩
  let C : G.Coloring (Fin n) := SimpleGraph.Coloring.mk col (by
    intro x y hadj he
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
    · exact CX.valid (show (G.induce X).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj)
        (by simpa only [col, dite_eq_left hx, dite_eq_left hy] using he)
    · exact hcross x hx y hy hadj
    · exact hcross y hy x hx hadj.symm
    · exact CY.valid (show (deleteVertices G X).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj)
        (by simpa only [col, dite_eq_right hx, dite_eq_right hy] using he))
  apply (chi_le_iff_colorable G n).mpr
  exact ⟨C⟩

/-- Vertex-criticality implies connectedness: otherwise each component can
use the lower palette attained after deleting a vertex from the other side. -/
theorem vertexCritical_connected (G : SimpleGraph V) [Finite V]
    (h : VertexCritical G) : G.Connected := by
  obtain ⟨x⟩ := h.1
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
  refine ⟨x, ?_⟩
  intro y
  by_contra hxy
  let X : Set V := {z | G.Reachable x z}
  have hx : x ∈ X := SimpleGraph.Reachable.rfl
  have hy : y ∉ X := hxy
  have hcross : ∀ a ∈ X, ∀ b ∉ X, ¬G.Adj a b := by
    intro a ha b hb hab
    exact hb ((show G.Reachable x a from ha).trans hab.reachable)
  have hs : X ⊆ ({y}ᶜ : Set V) := by
    intro a ha
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hay
    exact hy (hay ▸ ha)
  have ht : Xᶜ ⊆ ({x}ᶜ : Set V) := by
    intro a ha
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hax
    exact ha (by simpa [hax] using hx)
  have hL := chi_induce_mono G hs
  have hR := chi_induce_mono G ht
  have hmax := chi_partition_le_max G X hcross
  have hycrit := h.2 y
  have hxcrit := h.2 x
  change chi (G.induce X) ≤ chi (deleteVertices G {y}) at hL
  change chi (deleteVertices G X) ≤ chi (deleteVertices G {x}) at hR
  omega

/-- The join of two vertex-critical graphs is vertex-critical. -/
theorem vertexCritical_join (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (hG : VertexCritical G) (hH : VertexCritical H) :
    VertexCritical (join G H) := by
  obtain ⟨v⟩ := hG.1
  refine ⟨⟨Sum.inl v⟩, ?_⟩
  intro z
  rw [chi_join]
  cases z with
  | inl x =>
    rw [chi_delete_join_singleton_left]
    have h := hG.2 x
    omega
  | inr y =>
    rw [chi_delete_join_singleton_right]
    have h := hH.2 y
    omega

/-- A join of double-critical graphs is double-critical. Old edges keep their
losses and cross-edges save one color in each vertex-critical factor. -/
theorem doubleCritical_join (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (hG : IsDoubleCritical G) (hH : IsDoubleCritical H) :
    IsDoubleCritical (join G H) := by
  let _ := hG.1.nonempty
  let _ := hH.1.nonempty
  have hvG := vertexCritical_of_doubleCritical G hG
  have hvH := vertexCritical_of_doubleCritical H hH
  refine ⟨join_connected G H, ?_⟩
  intro a b hab
  rw [chi_join]
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      rw [chi_delete_join_pair_left]
      have h := hG.2 a b hab
      omega
    | inr b =>
      rw [chi_delete_join_pair_cross]
      have h1 := hvG.2 a
      have h2 := hvH.2 b
      omega
  | inr a =>
    cases b with
    | inl b =>
      have hset : ({Sum.inr a, Sum.inl b} : Set (V ⊕ W)) =
          {Sum.inl b, Sum.inr a} := by ext z; simp [or_comm]
      rw [hset, chi_delete_join_pair_cross]
      have h1 := hvG.2 b
      have h2 := hvH.2 a
      omega
    | inr b =>
      rw [chi_delete_join_pair_right]
      have h := hH.2 a b hab
      omega

/-- The one-vertex edgeless graph is double-critical (K1). -/
theorem doubleCritical_one : IsDoubleCritical (⊥ : SimpleGraph PUnit) := by
  exact ⟨SimpleGraph.Connected.of_subsingleton, fun _ _ h => False.elim h⟩

/-- Cone lemma (Lemma 1.3), endpoint-deletion form, for nonempty G. -/
theorem doubleCritical_cone_iff (G : SimpleGraph V) [Finite V] [Nonempty V] :
    IsDoubleCritical (cone G : SimpleGraph (V ⊕ PUnit.{v+1})) ↔ IsDoubleCritical G := by
  constructor
  · intro h
    have hvc : VertexCritical G := by
      refine ⟨inferInstance, ?_⟩
      intro x
      have hh := h.2 (Sum.inl x) (Sum.inr PUnit.unit)
        (join_adj_cross G (⊥ : SimpleGraph PUnit.{v+1}) x PUnit.unit)
      change chi (deleteVertices (join G (⊥ : SimpleGraph PUnit.{v+1}))
        {Sum.inl x, Sum.inr PUnit.unit}) + 2 = chi (cone G : SimpleGraph (V ⊕ PUnit.{v+1})) at hh
      rw [chi_delete_join_pair_cross, chi_cone] at hh
      have hs : ({PUnit.unit} : Set PUnit.{v+1}) = Set.univ := by
        ext z
        simp
      rw [hs, chi_delete_univ] at hh
      omega
    refine ⟨vertexCritical_connected G hvc, ?_⟩
    intro x y hab
    have hh := h.2 (Sum.inl x) (Sum.inl y) hab
    change chi (deleteVertices (join G (⊥ : SimpleGraph PUnit.{v+1}))
      {Sum.inl x, Sum.inl y}) + 2 = chi (cone G : SimpleGraph (V ⊕ PUnit.{v+1})) at hh
    rw [chi_delete_join_pair_left, chi_cone] at hh
    have h1 : chi (⊥ : SimpleGraph PUnit.{v+1}) = 1 := by
      simp [chi, SimpleGraph.chromaticNumber_bot]
    omega
  · intro h
    exact doubleCritical_join G (⊥ : SimpleGraph PUnit.{v+1}) h doubleCritical_one

theorem cone_complete_iff (G : SimpleGraph V) : cone G = ⊤ ↔ G = ⊤ := by
  rw [cone, join_complete_iff]
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    ext x y
    have hxy : x = y := Subsingleton.elim _ _
    simp [hxy]

end DoubleCritical
