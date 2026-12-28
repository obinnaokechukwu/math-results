module

public import DoubleCritical.Lemma52
public import DoubleCritical.PhaseOuterGeometry
import Lean.Elab.Tactic.Omega

/-! §7 local target instantiation. For a loss-one edge the two endpoints
are the exact Lemma 5.2 target (loss one versus induced chromatic two).
For a marked subset, the prescribed induced graph and actual induced
graph have identical chromatic number, so the manuscript's strict
inequality supplies the same premise. All sets are actual finite sets,
not arbitrary target hypotheses. -/
@[expose] public section
namespace DoubleCritical.PhaseData

open DoubleCritical.ProductIsolation

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable [Fintype B] [DecidableEq B] [Nonempty P]
variable (D : PhaseData V P B K)

variable {p s q h : ℕ} (H : D.Conditions p s q h)
variable (S : D.Separators H)

include H S in
theorem edge_target_lemma52 (hs : s=9*p) (hp : 2≤p) (hh : 2≤h)
    (x y : V) (ha : D.graph.Adj x y) (hl : loss D.graph {x,y}=1) :
    ∃ ρ : P, RequestConditions D.graph ({x,y}:Set V)
      (D.indexedObstruction ρ ({x,y}:Finset V))
      (D.allowedSet ρ ({x,y}:Finset V)) := by
  classical
  let X : Finset V := {x,y}
  have hset : (X : Set V) = {x,y} := by
    ext v
    simp [X]
  have hcard : X.card≤h := by
    have hxy := D.graph.ne_of_adj ha
    simpa [X,hxy] using hh
  have hr := D.loss_exact H hs X hcard
  rw [hset,hl] at hr
  obtain ⟨ρ,hρ⟩ := D.exists_max_phase X
  have hc : D.recognitionCount X < chi (D.graph.induce (X:Set V)) := by
    rw [hset,D.chi_induced_edge x y ha,← hr]
    decide
  refine ⟨ρ,?_⟩
  have he := D.lemma52_requestConditions H S ρ X hs hp hcard hρ hc
  simpa only [hset,X] using he

include H S in
theorem marked_target_lemma52 (hs : s=9*p) (hp : 2≤p)
    (X : Set D.marks) (hx : D.markedRecognition X < chi (D.prescribedMarkedGraph.induce X)) :
    ∃ ρ : P, RequestConditions D.graph (D.markedTargetFinset X : Set V)
      (D.indexedObstruction ρ (D.markedTargetFinset X))
      (D.allowedSet ρ (D.markedTargetFinset X)) := by
  classical
  obtain ⟨ρ,hρ⟩ := D.exists_max_phase (D.markedTargetFinset X)
  have hc := chi_congr (D.markedTargetIso X)
  rw [hc] at hx
  exact ⟨ρ,D.lemma52_requestConditions H S ρ (D.markedTargetFinset X)
    hs hp (D.markedTargetFinset_card H X) hρ hx⟩

end DoubleCritical.PhaseData
