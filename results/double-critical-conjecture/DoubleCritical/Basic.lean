module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.Sum

/-! # Finite chromatic losses
Canonical Mathlib vertex colorings, induced vertex deletion and the exact connected
double-critical predicate (manuscript §1, equation (1)). -/

@[expose] public section

namespace DoubleCritical

universe u v
variable {V : Type u} {W : Type v}

/-- Finite natural-valued chromatic number, agreeing with Mathlib's ENat value. -/
noncomputable def chi (G : SimpleGraph V) : ℕ := G.chromaticNumber.toNat

/-- Delete vertices, not merely the edges incident with them. -/
def deleteVertices (G : SimpleGraph V) (X : Set V) : SimpleGraph (Xᶜ : Set V) :=
  G.induce Xᶜ

/-- Chromatic loss on deleting a set. -/
noncomputable def loss (G : SimpleGraph V) (X : Set V) : ℕ :=
  chi G - chi (deleteVertices G X)

/-- A nonempty finite graph is vertex-critical when deleting any vertex saves one color. -/
def VertexCritical (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ ∀ x : V, chi (deleteVertices G {x}) + 1 = chi G

/-- The standard connected double-critical condition: deleting both endpoints
of every edge saves exactly two colors. Connectedness includes nonemptiness. -/
def IsDoubleCritical (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ x y : V, G.Adj x y →
    chi (deleteVertices G {x, y}) + 2 = chi G

/-- The exact explicit threshold from Theorem 1.1. -/
def kStar : ℕ := 10 * 2 ^ 100 * 3 ^ 95 + 1

/-- Counterexample at a prescribed chromatic number. All finite vertex sets
are represented up to relabeling by Fin n. -/
def CounterexampleAt (k : ℕ) : Prop :=
  ∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
    IsDoubleCritical G ∧ G ≠ ⊤ ∧ chi G = k

/-- The exact headline quantifiers, recorded as a target predicate only. -/
def MainCounterexampleClaim : Prop :=
  (∀ k : ℕ, kStar ≤ k → CounterexampleAt k) ∧
  (∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
    IsDoubleCritical G ∧ G ≠ ⊤ ∧ chi G = kStar ∧
      ∀ x : Fin n, ¬ G.IsUniversal x) ∧
  (∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
    IsDoubleCritical G ∧ G ≠ ⊤ ∧ chi G = kStar + 1 ∧
      ∃! x : Fin n, G.IsUniversal x)

/-- Finite graphs have a proper coloring at their chromatic number. -/
theorem colorable_chi (G : SimpleGraph V) [Finite V] : G.Colorable (chi G) :=
  G.colorable_chromaticNumber_of_fintype

theorem chromaticNumber_ne_top (G : SimpleGraph V) [Finite V] :
    G.chromaticNumber ≠ ⊤ := by
  exact SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨chi G, colorable_chi G⟩

theorem natCast_chi (G : SimpleGraph V) [Finite V] :
    (chi G : ℕ∞) = G.chromaticNumber :=
  ENat.natCast_toNat (chromaticNumber_ne_top G)

/-- Exact correspondence of natural color bounds to Mathlib Colorable. -/
theorem chi_le_iff_colorable (G : SimpleGraph V) [Finite V] (n : ℕ) :
    chi G ≤ n ↔ G.Colorable n := by
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable, ← natCast_chi G]
  exact ENat.natCast_le_natCast.symm

theorem chi_le_of_coloring (G : SimpleGraph V) [Finite V]
    {α : Type*} [Fintype α] (C : G.Coloring α) :
    chi G ≤ Fintype.card α :=
  (chi_le_iff_colorable G _).mpr C.colorable

theorem chi_le_of_hom {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] (f : G →g H) : chi G ≤ chi H :=
  (chi_le_iff_colorable G _).mpr ((colorable_chi H).of_hom f)

theorem chi_congr {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] (f : G ≃g H) : chi G = chi H :=
  le_antisymm (chi_le_of_hom f.toHom) (chi_le_of_hom f.symm.toHom)

theorem chi_empty (G : SimpleGraph V) [IsEmpty V] : chi G = 0 := by
  simp [chi, SimpleGraph.chromaticNumber_eq_zero_of_isEmpty]

/-- Restricting a coloring to an induced vertex set cannot require more colors. -/
theorem chi_induce_le (G : SimpleGraph V) [Finite V] (X : Set V) :
    chi (G.induce X) ≤ chi G := by
  apply chi_le_of_hom
  exact ⟨Subtype.val, fun h => h⟩

theorem chi_induce_mono (G : SimpleGraph V) [Finite V] {X Y : Set V}
    (hXY : X ⊆ Y) : chi (G.induce X) ≤ chi (G.induce Y) :=
  chi_le_of_hom (G.induceHomOfLE hXY).toHom

/-- The unused colors disappear by passing to the finite range of a coloring.
This keeps nonempty classes explicit, and is the lower-bound palette argument. -/
theorem chi_le_used_palette (G : SimpleGraph V) [Fintype V]
    {α : Type*} [DecidableEq α] (C : G.Coloring α) :
    chi G ≤ (Finset.univ.image C).card := by
  let A : Finset α := Finset.univ.image C
  let D : G.Coloring A := SimpleGraph.Coloring.mk
    (fun x => ⟨C x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩)
    (fun h he => C.valid h (congrArg Subtype.val he))
  have h := chi_le_of_coloring G D
  simpa [A] using h

/-- Partition a graph into X and its complement and use disjoint palettes,
proving equation (1)'s upper bound on loss without cross-edge assumptions. -/
theorem chi_partition_le (G : SimpleGraph V) [Finite V] (X : Set V) :
    chi G ≤ chi (G.induce X) + chi (deleteVertices G X) := by
  classical
  obtain ⟨CX⟩ := colorable_chi (G.induce X)
  obtain ⟨CY⟩ := colorable_chi (deleteVertices G X)
  let col : V → Fin (chi (G.induce X)) ⊕ Fin (chi (deleteVertices G X)) :=
    fun x => if h : x ∈ X then Sum.inl (CX ⟨x, h⟩)
      else Sum.inr (CY ⟨x, h⟩)
  let C : G.Coloring (Fin (chi (G.induce X)) ⊕ Fin (chi (deleteVertices G X))) :=
    SimpleGraph.Coloring.mk col (by
      intro x y hadj he
      by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
      · exact CX.valid (show (G.induce X).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj)
          (Sum.inl.inj (by simpa only [col, dite_eq_left hx, dite_eq_left hy] using he))
      · simp [col, hx, hy] at he
      · simp [col, hx, hy] at he
      · exact CY.valid (show (deleteVertices G X).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj)
          (Sum.inr.inj (by simpa only [col, dite_eq_right hx, dite_eq_right hy] using he)))
  simpa using chi_le_of_coloring G C

theorem loss_le_chi (G : SimpleGraph V) [Finite V] (X : Set V) :
    loss G X ≤ chi (G.induce X) := by
  have h := chi_partition_le G X
  unfold loss
  omega

theorem loss_add_deleted_chi (G : SimpleGraph V) [Finite V] (X : Set V) :
    loss G X + chi (deleteVertices G X) = chi G := by
  have h := chi_induce_le G Xᶜ
  unfold loss deleteVertices
  omega

/-- A singleton induced graph is colorable with one color. -/
theorem chi_induce_singleton_le (G : SimpleGraph V) [Finite V] (x : V) :
    chi (G.induce {x}) ≤ 1 := by
  let C : (G.induce {x}).Coloring (Fin 1) :=
    SimpleGraph.Coloring.mk (fun _ => 0) (by
      intro u v hadj
      have hu : u.val = x := u.property
      have hv : v.val = x := v.property
      change G.Adj u.val v.val at hadj
      rw [hu, hv] at hadj
      exact (G.loopless.irrefl x hadj).elim)
  simpa using chi_le_of_coloring (G.induce {x}) C

theorem chi_delete_singleton_bound (G : SimpleGraph V) [Finite V] (x : V) :
    chi G ≤ chi (deleteVertices G {x}) + 1 := by
  have h := chi_partition_le G ({x} : Set V)
  have h' := chi_induce_singleton_le G x
  omega

/-- Restoring at most two vertices costs at most two colors. -/
theorem chi_induce_pair_le (G : SimpleGraph V) [Finite V] (x y : V) :
    chi (G.induce {x, y}) ≤ 2 := by
  classical
  let C : (G.induce {x, y}).Coloring (Fin 2) :=
    SimpleGraph.Coloring.mk (fun v => if v.val = x then 0 else 1) (by
      intro a b hadj he
      have ha : a.val = x ∨ a.val = y := by
        rcases Set.mem_insert_iff.mp a.property with h | h
        · exact Or.inl h
        · exact Or.inr (Set.mem_singleton_iff.mp h)
      have hb : b.val = x ∨ b.val = y := by
        rcases Set.mem_insert_iff.mp b.property with h | h
        · exact Or.inl h
        · exact Or.inr (Set.mem_singleton_iff.mp h)
      change G.Adj a.val b.val at hadj
      by_cases hax : a.val = x <;> by_cases hbx : b.val = x
      · rw [hax, hbx] at hadj
        exact G.loopless.irrefl x hadj
      · simp [hax, hbx] at he
      · simp [hax, hbx] at he
      · rw [ha.resolve_left hax, hb.resolve_left hbx] at hadj
        exact G.loopless.irrefl y hadj)
  simpa using chi_le_of_coloring (G.induce {x, y}) C

theorem chi_delete_pair_bound (G : SimpleGraph V) [Finite V] (x y : V) :
    chi G ≤ chi (deleteVertices G {x, y}) + 2 := by
  have h := chi_partition_le G ({x, y} : Set V)
  have h' := chi_induce_pair_le G x y
  omega

/-- If a coloring of the vertex-deleted graph saves two colors at an edge,
then the deletion has exactly the required chromatic number. -/
theorem endpoint_critical_of_colorable (G : SimpleGraph V) [Finite V]
    {x y : V} {k : ℕ} (hk : chi G = k + 2)
    (C : (deleteVertices G {x, y}).Colorable k) :
    chi (deleteVertices G {x, y}) + 2 = chi G := by
  have h := (chi_le_iff_colorable (deleteVertices G {x, y}) k).mpr C
  have h' := chi_delete_pair_bound G x y
  omega

end DoubleCritical
