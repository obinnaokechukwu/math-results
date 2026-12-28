module

public import DoubleCritical.PhaseGraph
public import Mathlib.Data.Finset.Card

/-! # Deterministic recognition conditions (§6.1).
These hypotheses are exactly the three conditions to be established by
the manuscript's random construction, not additional assumptions in the
headline theorem. Their deterministic consequence will count coloring
classes after deletion of every set of at most h vertices. -/

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]

variable (D : PhaseData V P B K)

noncomputable def unionBins (I : Finset (P × B)) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ i ∈ I, x ∈ D.bin i.1 i.2)

noncomputable def unionWitnesses (_D : PhaseData V P B K) (W : P → B → Finset V) (π : P) (U : Finset B) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ b ∈ U, x ∈ W π b)

def large (S : Finset V) : Prop := 200 ≤ (S \ D.marks).card

noncomputable def recognitionCount (X : Finset V) : ℕ :=
  Finset.univ.sup (fun π : P => (X ∩ D.special π).card)

structure Conditions (p s q h : ℕ) where
  specialCard : ∀ π, (D.special π).card = p
  binCount : Fintype.card B = s
  markedCard : D.marks.card ≤ h
  largeParameters : 2*h ≤ 10*p ∧ 200+h < q
  witness : P → B → Finset V
  witnessCard : ∀ π b, (witness π b).card = q
  witnessSubset : ∀ π b, witness π b ⊆ D.bin π b
  witnessSpecial : ∀ π b x y, x ∈ witness π b → y ∈ D.special π → D.graph.Adj x y
  crossBinIntersection : ∀ π ρ b c, π ≠ ρ → ((D.bin π b) ∩ (D.bin ρ c)).card ≤ 32
  recognize : ∀ S : Finset V, D.Stable S → D.large S →
    ∃! i : P × B, S ⊆ D.bin i.1 i.2
  coverage : ∀ I : Finset (P × B), I.card ≤ 10*p →
    (Finset.univ \ D.unionBins I).card ≤ 2000*p →
    ∃ π : P, 4*(I.filter (fun i => i.1 = π)).card + p > 4*s
  missing : ∀ (π : P) (U : Finset B) (I : Finset (P × B)),
    1 ≤ U.card → 4*U.card ≤ p → I.card ≤ U.card →
    (∀ i ∈ I, i.1 ≠ π) →
    ((D.unionWitnesses witness π U) ∩ D.unionBins I).card < (q-200-h)*U.card

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
/-- At most one marked vertex is in any bin, from the same-block condition. -/
theorem bin_marked_card_le_one (π : P) (b : B) :
    ((D.bin π b) ∩ D.marks).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact D.binAtMostOnePerBlock π b x y (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
    (D.marksSameBlock x y (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2)

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
/-- Deleting X in the displayed coloring removes exactly the colors of the
special vertices of X; all bin names remain available. -/
noncomputable def displayedDeletionColoring (π : P) (X : Finset V) :
    (deleteVertices D.graph (X : Set V)).Coloring (↥(D.special π \ X : Finset V) ⊕ B) := by
  classical
  let col : ((X : Set V)ᶜ : Set V) → ↥(D.special π \ X : Finset V) ⊕ B :=
    fun x => if h : x.val ∈ D.special π then
      Sum.inl ⟨x.val, Finset.mem_sdiff.mpr ⟨h,x.property⟩⟩
      else Sum.inr (Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π h)))
  refine SimpleGraph.Coloring.mk col ?_
  intro x y hadj he
  change D.graph.Adj x.val y.val at hadj
  by_cases hx : x.val ∈ D.special π <;> by_cases hy : y.val ∈ D.special π
  · have hs : (Sum.inl (⟨x.val,Finset.mem_sdiff.mpr ⟨hx,x.property⟩⟩ :
        ↥(D.special π \ X : Finset V)) : ↥(D.special π \ X : Finset V) ⊕ B) =
        Sum.inl (⟨y.val,Finset.mem_sdiff.mpr ⟨hy,y.property⟩⟩ :
          ↥(D.special π \ X : Finset V)) := by
      simpa only [col,dite_eq_left hx,dite_eq_left hy] using he
    have hxy : (⟨x.val,Finset.mem_sdiff.mpr ⟨hx,x.property⟩⟩ :
        ↥(D.special π \ X : Finset V)) = ⟨y.val,Finset.mem_sdiff.mpr ⟨hy,y.property⟩⟩ :=
      Sum.inl.inj hs
    exact hadj.1 (congrArg (fun z : ↥(D.special π \ X : Finset V) => z.val) hxy)
  · simp [col,hx,hy] at he
  · simp [col,hx,hy] at he
  · have hs : (Sum.inr (Classical.choose (ExistsUnique.exists
        (D.unique_bin_of_ordinary π hx))) : ↥(D.special π \ X : Finset V) ⊕ B) =
        Sum.inr (Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π hy))) := by
      simpa only [col,dite_eq_right hx,dite_eq_right hy] using he
    have hi : Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π hx)) =
        Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π hy)) :=
      Sum.inr.inj hs
    have hb₁ := Classical.choose_spec (ExistsUnique.exists (D.unique_bin_of_ordinary π hx))
    have hb₂ := Classical.choose_spec (ExistsUnique.exists (D.unique_bin_of_ordinary π hy))
    rw [← hi] at hb₂
    exact D.bin_stable π _ x.val hb₁ y.val hb₂ hadj

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem deletion_chi_le_displayed (π : P) (X : Finset V) :
    chi (deleteVertices D.graph (X : Set V)) ≤ (D.special π \ X).card + Fintype.card B := by
  have hc := chi_le_of_coloring (deleteVertices D.graph (X : Set V))
    (D.displayedDeletionColoring π X)
  rw [Fintype.card_sum, Fintype.card_coe (D.special π \ X)] at hc
  exact hc

end DoubleCritical.PhaseData
