module
public import StagedDecoderReplay
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Iterate primitive *interpreter* instructions, not simulated
machine transitions. Parsing, initialization and transition-table
lookups occupy instructions in this same trace. -/
def texHierarchyPrimitiveRunMaterial {X : Type} (step : X→X):Nat→X→X
  | 0,c=>c
  | t+1,c=>texHierarchyPrimitiveRunMaterial step t (step c)

structure TexHierarchyClockResultMaterial (X : Type) where
  finish : X
  paid : Nat
  decision : Option Bool

/-- The primitive unary-clock semantics: at each remaining mark,
check the interpreter's decision or execute ONE primitive instruction
and consume one mark. Unlike a clock on simulated transitions, this
also limits arbitrarily long description parsing and initialization.
Timeout rejects. A decision reached only at exhaustion is not used. -/
def texHierarchyPrimitiveClockMaterial {X : Type} (step : X→X) (answer : X→Option Bool):
    Nat→X→TexHierarchyClockResultMaterial X
  | 0,c=>⟨c,0,none⟩
  | fuel+1,c=>match answer c with
    | some b=>⟨c,0,some b⟩
    | none=>
      let r:=texHierarchyPrimitiveClockMaterial step answer fuel (step c)
      ⟨r.finish,r.paid+1,r.decision⟩

/-- Every finite primitive-clock run uses at most the marks supplied,
and its endpoint is exactly the measured actual primitive prefix.
A timeout consumes all marks; success occurs strictly before
exhaustion. This is an operational counting lemma, not a construction
of the finite universal interpreter or the unary clock producer. -/
theorem texHierarchyPrimitiveClockExactMaterial {X : Type}
    (step : X→X) (answer : X→Option Bool) (fuel : Nat) (c : X):
    let r:=texHierarchyPrimitiveClockMaterial step answer fuel c
    r.paid≤fuel ∧ r.finish=texHierarchyPrimitiveRunMaterial step r.paid c ∧
    (r.decision=none→r.paid=fuel) ∧
    (∀ b,r.decision=some b→r.paid<fuel) :=by
  induction fuel generalizing c with
  | zero=>simp [texHierarchyPrimitiveClockMaterial,texHierarchyPrimitiveRunMaterial]
  | succ fuel ih=>
    cases decided : answer c with
    | some b=>simp [texHierarchyPrimitiveClockMaterial,decided,texHierarchyPrimitiveRunMaterial]
    | none=>
      let r:=texHierarchyPrimitiveClockMaterial step answer fuel (step c)
      have prior:=ih (step c)
      change r.paid≤fuel ∧ r.finish=texHierarchyPrimitiveRunMaterial step r.paid (step c) ∧
        (r.decision=none→r.paid=fuel) ∧ (∀ b,r.decision=some b→r.paid<fuel) at prior
      simp only [texHierarchyPrimitiveClockMaterial,decided]
      change r.paid+1≤fuel+1 ∧ r.finish=texHierarchyPrimitiveRunMaterial step r.paid (step c) ∧
        (r.decision=none→r.paid+1=fuel+1) ∧ (∀ b,r.decision=some b→r.paid+1<fuel+1)
      exact ⟨Nat.succ_le_succ prior.1,prior.2.1,
        fun absent=>congrArg Nat.succ (prior.2.2.1 absent),
        fun b present=>Nat.succ_lt_succ (prior.2.2.2 b present)⟩

/-- If an actual primitive interpreter trace first decides at t
strictly before the prescribed limit, the clocked run reaches exactly
that same decision, without a second interpreter run or a future
decision premise. -/
theorem texHierarchyPrimitiveClockFirstDecisionMaterial {X : Type}
    (step : X→X) (answer : X→Option Bool) (t fuel : Nat) (c : X) (b : Bool)
    (within : t<fuel)
    (done : answer (texHierarchyPrimitiveRunMaterial step t c)=some b)
    (first : ∀ j<t,answer (texHierarchyPrimitiveRunMaterial step j c)=none):
    texHierarchyPrimitiveClockMaterial step answer fuel c=⟨texHierarchyPrimitiveRunMaterial step t c,t,some b⟩ :=by
  induction t generalizing fuel c with
  | zero=>
    cases fuel with
    | zero=>omega
    | succ fuel=>
      change answer c=some b at done
      simp only [texHierarchyPrimitiveClockMaterial,done,texHierarchyPrimitiveRunMaterial]
  | succ t ih=>
    cases fuel with
    | zero=>omega
    | succ fuel=>
      have absent : answer c=none:=first 0 (by omega)
      have reached : answer (texHierarchyPrimitiveRunMaterial step t (step c))=some b:=done
      have earlier : ∀ j<t,answer (texHierarchyPrimitiveRunMaterial step j (step c))=none:=
        fun j hj=>first (j+1) (by omega)
      have previous:=ih fuel (step c) (by omega) reached earlier
      simp only [texHierarchyPrimitiveClockMaterial,absent,previous,texHierarchyPrimitiveRunMaterial]

end TwoTapes.Physical.Preparation
