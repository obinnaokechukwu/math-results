module

public import DoubleCritical.Basic

/-! # Exact phase graph (§5, §6.1)
This is a deterministic construction, not a probabilistic hypothesis. The
graph has an edge iff distinct vertices never share a bin, except that
marked pairs use the prescribed marked graph. The marks live in one block.
Every phase consists of singleton specials and bins partitioning the rest. -/

@[expose] public section

namespace DoubleCritical

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [DecidableEq V]

structure PhaseData (V : Type u) (P : Type v) (B : Type w) (K : Type z)
    [DecidableEq V] where
  block : V → K
  root : P → K
  marks : Finset V
  markedGraph : SimpleGraph V
  special : P → Finset V
  bin : P → B → Finset V
  specialRoot : ∀ π x, x ∈ special π → block x = root π
  marksSameBlock : ∀ x y, x ∈ marks → y ∈ marks → block x = block y
  binAtMostOnePerBlock : ∀ π b x y, x ∈ bin π b → y ∈ bin π b → block x = block y → x = y
  specialBinDisjoint : ∀ π b, Disjoint (special π) (bin π b)
  binsDisjoint : ∀ π b c, b ≠ c → Disjoint (bin π b) (bin π c)
  partition : ∀ π x, x ∈ special π ∨ ∃ b, x ∈ bin π b
  marksSpecialClique : ∀ π x y, x ∈ marks → y ∈ marks → x ∈ special π →
    y ∈ special π → x ≠ y → markedGraph.Adj x y

namespace PhaseData

variable (D : PhaseData V P B K)

/-- Adjacency on all vertices uses only the prescribed marked graph for
pairs of marks, and otherwise the global no-shared-bin relation. -/
def graph : SimpleGraph V where
  Adj x y := x ≠ y ∧
    ((x ∈ D.marks ∧ y ∈ D.marks → D.markedGraph.Adj x y) ∧
     (¬(x ∈ D.marks ∧ y ∈ D.marks) → ∀ π b, ¬ (x ∈ D.bin π b ∧ y ∈ D.bin π b)))
  symm := by
    constructor
    intro x y h
    refine ⟨h.1.symm, ?_, ?_⟩
    · intro hm
      exact D.markedGraph.adj_symm (h.2.1 ⟨hm.2, hm.1⟩)
    · intro hm π b he
      exact h.2.2 (fun h' => hm ⟨h'.2,h'.1⟩) π b ⟨he.2,he.1⟩
  loopless := by
    constructor
    intro x hx
    exact hx.1 rfl

theorem adj_marked_iff {x y : V} (hx : x ∈ D.marks) (hy : y ∈ D.marks) :
    D.graph.Adj x y ↔ D.markedGraph.Adj x y := by
  constructor
  · intro h
    exact h.2.1 ⟨hx,hy⟩
  · intro h
    exact ⟨D.markedGraph.ne_of_adj h, fun _ => h, fun hh => (hh ⟨hx,hy⟩).elim⟩

theorem adj_unmarked_pair_iff {x y : V} (h : ¬(x ∈ D.marks ∧ y ∈ D.marks)) :
    D.graph.Adj x y ↔ x ≠ y ∧ ∀ π b, ¬(x ∈ D.bin π b ∧ y ∈ D.bin π b) := by
  constructor
  · intro he
    exact ⟨he.1,he.2.2 h⟩
  · intro he
    exact ⟨he.1,fun hm => (h hm).elim,fun _ => he.2⟩

/-- Stable sets are represented with the exact pairwise nonadjacency
condition, which does not require choosing a coloring. -/
def Stable (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, ¬D.graph.Adj x y

theorem bin_stable (π : P) (b : B) : D.Stable (D.bin π b) := by
  intro x hx y hy h
  by_cases hm : x ∈ D.marks ∧ y ∈ D.marks
  · exact h.1 (D.binAtMostOnePerBlock π b x y hx hy (D.marksSameBlock x y hm.1 hm.2))
  · exact h.2.2 hm π b ⟨hx,hy⟩

theorem special_clique (π : P) {x y : V}
    (hx : x ∈ D.special π) (hy : y ∈ D.special π) (hne : x ≠ y) : D.graph.Adj x y := by
  refine ⟨hne, ?_, ?_⟩
  · intro hm
    exact D.marksSpecialClique π x y hm.1 hm.2 hx hy hne
  · intro _ ρ b h
    exact hne (D.binAtMostOnePerBlock ρ b x y h.1 h.2
      ((D.specialRoot π x hx).trans (D.specialRoot π y hy).symm))

theorem unique_bin_of_ordinary (π : P) {x : V} (hx : x ∉ D.special π) :
    ∃! b, x ∈ D.bin π b := by
  obtain hs | ⟨b,hb⟩ := D.partition π x
  · exact (hx hs).elim
  · refine ⟨b,hb,?_⟩
    intro c hc
    by_contra hne
    exact Finset.disjoint_left.mp (D.binsDisjoint π c b hne) hc hb

/-- Displayed colors consist of one private color per special vertex and
one available name per bin. All old graph adjacencies are respected. -/
noncomputable def displayedColoring (π : P) :
    D.graph.Coloring ((D.special π) ⊕ B) := by
  classical
  let col : V → (D.special π) ⊕ B :=
    fun x => if h : x ∈ D.special π then Sum.inl ⟨x,h⟩
      else Sum.inr (Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π h)))
  refine SimpleGraph.Coloring.mk col ?_
  intro x y hadj he
  by_cases hx : x ∈ D.special π <;> by_cases hy : y ∈ D.special π
  · have hs : (Sum.inl (⟨x,hx⟩ : ↥(D.special π)) : (D.special π) ⊕ B) =
        Sum.inl (⟨y,hy⟩ : ↥(D.special π)) := by
      simpa only [col,dite_eq_left hx,dite_eq_left hy] using he
    have hxy : (⟨x,hx⟩ : ↥(D.special π)) = ⟨y,hy⟩ := Sum.inl.inj hs
    exact hadj.1 (congrArg (fun z : ↥(D.special π) => z.val) hxy)
  · simp [col,hx,hy] at he
  · simp [col,hx,hy] at he
  · have hs : (Sum.inr (Classical.choose (ExistsUnique.exists
        (D.unique_bin_of_ordinary π hx))) : (D.special π) ⊕ B) =
        Sum.inr (Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π hy))) := by
      simpa only [col,dite_eq_right hx,dite_eq_right hy] using he
    have hi : Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π hx)) =
        Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π hy)) :=
      Sum.inr.inj hs
    have hb₁ := Classical.choose_spec (ExistsUnique.exists (D.unique_bin_of_ordinary π hx))
    have hb₂ := Classical.choose_spec (ExistsUnique.exists (D.unique_bin_of_ordinary π hy))
    rw [← hi] at hb₂
    exact D.bin_stable π _ x hb₁ y hb₂ hadj

theorem displayed_chi_le [Finite V] [Fintype B] (π : P) :
    chi D.graph ≤ (D.special π).card + Fintype.card B := by
  simpa using chi_le_of_coloring D.graph (D.displayedColoring π)

end PhaseData
end DoubleCritical
