module

public import DoubleCritical.PhaseUniformHfit
public import DoubleCritical.PhaseCommonOuterInputs
public import DoubleCritical.NoUniversalExtension
import Lean.Elab.Tactic.Omega

/-! One common old join for the full edge-and-marked target list.
Uniform width is discharged on the original phase factor, not on Q. -/

@[expose] public section
namespace DoubleCritical.PhaseData

open DoubleCritical.ProductIsolation
open scoped BigOperators

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable [Fintype B] [DecidableEq B] [Nonempty P] [Nontrivial K]

theorem phase_uniform_outer_inputs
    (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)
    (T : D.Types H) (S : D.Separators H) (hs : s=9*p) (hh : 2≤h)
    (hq : 2≤q) (hroot : Function.Surjective D.root) :
    let R := uniformCopyCount (Fintype.card V) (Fintype.card P) h
    let J := copyJoin (I:=Fin R) D.graph
    let Q := OuterTargets J D.prescribedMarkedGraph D.markedRecognition
    ∃ i₀ : Fin R,
    let X : Q→Set (Fin R×V) := outerTargetSet (D.phaseOuterMark i₀)
    ∃ (Aline : Q→Type) (_ : ∀ t,Fintype (Aline t)) (NX : ∀ t,Aline t→Set (Fin R×V)),
      chi J=R*(p+s) ∧ (∀ x,¬J.IsUniversal x) ∧
      IsExtension J (commonBitNeighborhood D.graph i₀ (D.vertexType H T)) ∧
      (∀ t,IsExtension J (NX t)) ∧
      (∀ t,chi (deleteVertices (extensionGraph J (NX t))
        (joinVertexSet (X t) (∅ : Set (Aline t)))) = chi (deleteVertices J (X t))) ∧
      Fintype.card Q ≤ (R*Fintype.card V)^2+2^h ∧
      (∀ x y,J.Adj x y → loss J {x,y}=1 → ∃ t,X t={x,y}) ∧
      (∀ Y : Set D.marks,D.markedRecognition Y<chi (D.prescribedMarkedGraph.induce Y) →
        ∃ t,X t=D.phaseOuterMark i₀ '' Y) ∧
      MarkedProfile D.prescribedMarkedGraph D.graph
        (⟨Subtype.val,Subtype.val_injective⟩ : D.marks↪V) D.markedRecognition := by
  let R := uniformCopyCount (Fintype.card V) (Fintype.card P) h
  have hR : 2≤R := by unfold R uniformCopyCount; omega
  let i₀ : Fin R := ⟨0,by omega⟩
  let j₀ : Fin R := ⟨1,by omega⟩
  have hij : j₀≠i₀ := by
    intro he
    have hv : (1:ℕ)=0 := congrArg Fin.val he
    omega
  have hfit (ρ : P) (X : Finset V) (hX : X.card≤h)
      (j : ℕ) (width : Fin (Fintype.card (D.ObstructionIndices ρ X))→ℕ)
      (hj : 2^j<12*Fintype.card (D.Labels ρ X)*(Fintype.card (D.ObstructionIndices ρ X)+3))
      (hw : ∀ g,width g≤96*j) :
      (∑ g,width g)+1≤Fintype.card (Fin R) := by
    rw [Fintype.card_fin]
    exact D.phase_uniform_hfit H ρ X hX j width hj hw
  obtain ⟨Aline,enum,NX,hbit,hNX,hcost,hQ,hcover⟩ :=
    D.phase_common_outer_inputs_from_types H S T i₀ j₀ hij hs hh hfit
  refine ⟨i₀,Aline,enum,NX,?_,?_,hbit,hNX,hcost,?_,hcover,?_,D.phase_marked_profile H hs⟩
  · rw [chi_copyJoin,Fintype.card_fin,D.chi_exact H hs]
  · exact copyJoin_no_universal D.graph (D.phase_no_universal H hroot hq)
  · simpa only [Fintype.card_fin] using hQ
  · intro Y hY
    exact outerTargets_cover_marks (D.phaseOuterMark i₀) Y hY

end DoubleCritical.PhaseData
