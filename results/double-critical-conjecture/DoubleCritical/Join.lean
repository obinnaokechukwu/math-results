module

public import DoubleCritical.Basic

/-! # Joins and disjoint palettes
Binary join, connectedness, exact chromatic additivity. Manuscript §1 and §2
combine component colorings using their disjoint palettes. -/

@[expose] public section

namespace DoubleCritical

universe u v
variable {V : Type u} {W : Type v}

/-- Graph join: all cross edges, and exactly the old edges inside each summand. -/
def join (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inr x, Sum.inr y => H.Adj x y
    | _, _ => True
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact G.adj_symm h
    · trivial
    · trivial
    · exact H.adj_symm h
  loopless := by
    constructor
    intro x
    cases x with
    | inl a => exact G.loopless.irrefl a
    | inr b => exact H.loopless.irrefl b

@[simp] theorem join_adj_inl (G : SimpleGraph V) (H : SimpleGraph W) (x y : V) :
    (join G H).Adj (.inl x) (.inl y) ↔ G.Adj x y := Iff.rfl

@[simp] theorem join_adj_inr (G : SimpleGraph V) (H : SimpleGraph W) (x y : W) :
    (join G H).Adj (.inr x) (.inr y) ↔ H.Adj x y := Iff.rfl

@[simp] theorem join_adj_cross (G : SimpleGraph V) (H : SimpleGraph W) (x : V) (y : W) :
    (join G H).Adj (.inl x) (.inr y) := True.intro

@[simp] theorem join_adj_cross_rev (G : SimpleGraph V) (H : SimpleGraph W) (x : V) (y : W) :
    (join G H).Adj (.inr y) (.inl x) := True.intro

/-- Two nonempty joined factors form a connected graph, even when the individual
factors were disconnected. -/
theorem join_connected (G : SimpleGraph V) (H : SimpleGraph W)
    [Nonempty V] [Nonempty W] : (join G H).Connected := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w⟩ := ‹Nonempty W›
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨Sum.inl v, ?_⟩
  intro x
  cases x with
  | inl u =>
    exact (join_adj_cross G H v w).reachable.trans (join_adj_cross_rev G H u w).reachable
  | inr z => exact (join_adj_cross G H v z).reachable

/-- A coloring of the join restricts to proper colorings on both factors. -/
def restrictJoinLeft {G : SimpleGraph V} {H : SimpleGraph W} {α : Type*}
    (C : (join G H).Coloring α) : G.Coloring α :=
  SimpleGraph.Coloring.mk (fun x => C (Sum.inl x)) (fun h => C.valid h)

def restrictJoinRight {G : SimpleGraph V} {H : SimpleGraph W} {α : Type*}
    (C : (join G H).Coloring α) : H.Coloring α :=
  SimpleGraph.Coloring.mk (fun y => C (Sum.inr y)) (fun h => C.valid h)

/-- The two restrictions use disjoint sets of colors, since all cross pairs
are adjacent. -/
theorem join_palettes_disjoint {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] {α : Type*} [DecidableEq α]
    (C : (join G H).Coloring α) :
    Disjoint (Finset.univ.image (restrictJoinLeft C))
      (Finset.univ.image (restrictJoinRight C)) := by
  apply Finset.disjoint_left.mpr
  intro c hL hR
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hL
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hR
  exact C.valid (join_adj_cross G H x y) (hx.trans hy.symm)

/-- Exact chromatic additivity under joins. -/
theorem chi_join (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] : chi (join G H) = chi G + chi H := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  apply le_antisymm
  · obtain ⟨CG⟩ := colorable_chi G
    obtain ⟨CH⟩ := colorable_chi H
    let C : (join G H).Coloring (Fin (chi G) ⊕ Fin (chi H)) :=
      SimpleGraph.Coloring.mk
        (Sum.elim (fun x => Sum.inl (CG x)) (fun y => Sum.inr (CH y))) (by
          intro x y hadj he
          cases x with
          | inl x =>
            cases y with
            | inl y => exact CG.valid hadj (Sum.inl.inj he)
            | inr y => cases he
          | inr x =>
            cases y with
            | inl y => cases he
            | inr y => exact CH.valid hadj (Sum.inr.inj he))
    simpa using chi_le_of_coloring (join G H) C
  · obtain ⟨C⟩ := colorable_chi (join G H)
    let A := Finset.univ.image (restrictJoinLeft C)
    let B := Finset.univ.image (restrictJoinRight C)
    have hA : chi G ≤ A.card := chi_le_used_palette G (restrictJoinLeft C)
    have hB : chi H ≤ B.card := chi_le_used_palette H (restrictJoinRight C)
    have hd : Disjoint A B := join_palettes_disjoint C
    have hcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hd
    have hle : (A ∪ B).card ≤ chi (join G H) := by
      simpa using (A ∪ B).card_le_univ
    omega

/-- Exact natural-valued chromatic number of the one-vertex cone. -/
def cone (G : SimpleGraph V) : SimpleGraph (V ⊕ PUnit) :=
  join G (⊥ : SimpleGraph PUnit)

theorem chi_cone (G : SimpleGraph V) [Finite V] : chi (cone G) = chi G + 1 := by
  rw [cone, chi_join]
  simp [chi, SimpleGraph.chromaticNumber_bot]

/-- Every cone is connected, via its added universal vertex; this also handles
the empty old graph. -/
theorem cone_connected (G : SimpleGraph V) : (cone G).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨Sum.inr PUnit.unit, ?_⟩
  intro x
  cases x with
  | inl u => exact (join_adj_cross_rev G (⊥ : SimpleGraph PUnit) u PUnit.unit).reachable
  | inr z =>
    have hz : z = PUnit.unit := Subsingleton.elim _ _
    rw [hz]

end DoubleCritical
