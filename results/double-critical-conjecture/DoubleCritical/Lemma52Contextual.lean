module

public import DoubleCritical.PhaseBitProperty

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P]

/-- Conditional manuscript Lemma 5.2 package: the maximum phase is selected internally,
and the graph criticality and chromatic threshold follow from the same H/T/S. -/
theorem lemma52_contextual (D : PhaseData V P B K) {p s q h : ℕ}
    (H : D.Conditions p s q h) (T : D.Types H) (S : D.Separators H)
    (hs : s=9*p) (X : Finset V) (hX : X.card≤h)
    (hdef : chi (D.graph.induce (X : Set V)) > loss D.graph (X : Set V)) :
    VertexCritical D.graph ∧ 2 ≤ chi D.graph ∧
      ∃ ρ : P,
        DoubleCritical.ProductIsolation.RequestConditions D.graph (X : Set V) (D.indexedObstruction ρ X) (D.allowedSet ρ X) ∧
        Fintype.card (D.Labels ρ X) ≤ Fintype.card V+h ∧
        Fintype.card (D.ObstructionIndices ρ X) ≤ Fintype.card P+h*(Fintype.card P+h+1) := by
  classical
  have hp := T.specialAtLeastTwo
  have hchi : 2 ≤ chi D.graph := by
    rw [D.chi_exact H hs]
    omega
  have hcritical := D.vertexCritical_of_phase_conditions H T S hs
  obtain ⟨ρ,hmax⟩ := D.exists_max_phase X
  rw [D.loss_exact H hs X hX] at hdef
  exact ⟨hcritical,hchi,ρ,D.lemma52_requestConditions H S ρ X hs hp hX hmax hdef,
    D.lemma52_cardinal_bounds H ρ X hX⟩

end DoubleCritical.PhaseData
