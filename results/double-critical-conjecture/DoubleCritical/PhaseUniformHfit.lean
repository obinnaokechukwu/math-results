module

public import DoubleCritical.Lemma52
public import DoubleCritical.UniformBitBudget

/-! Uniform local width from a single phase factor's label and
obstruction counts, before any outer target family is chosen. -/

@[expose] public section
namespace DoubleCritical.PhaseData

open DoubleCritical.ProductIsolation
open scoped BigOperators

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B]

theorem phase_uniform_hfit (D : PhaseData V P B K)
    {p s q h : ℕ} (H : D.Conditions p s q h)
    (ρ : P) (X : Finset V) (hX : X.card≤h)
    (j : ℕ) (width : Fin (Fintype.card (D.ObstructionIndices ρ X))→ℕ)
    (hj : 2^j<12*Fintype.card (D.Labels ρ X)*(Fintype.card (D.ObstructionIndices ρ X)+3))
    (hw : ∀ g,width g≤96*j) :
    (∑ g,width g)+1≤uniformCopyCount (Fintype.card V) (Fintype.card P) h := by
  obtain ⟨hL,hO⟩ := D.lemma52_cardinal_bounds H ρ X hX
  exact uniform_width_fits (n:=Fintype.card V) (P:=Fintype.card P) (h:=h) width hL hO hj hw

end DoubleCritical.PhaseData
