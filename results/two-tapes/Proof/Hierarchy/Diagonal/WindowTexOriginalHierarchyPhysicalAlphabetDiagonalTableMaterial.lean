module
public import WindowTexOriginalHierarchyPhysicalAlphabetPhaseCanonicalMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

abbrev TexHierarchyPhysicalAlphabetPhaseControlMaterial (Q : Type):=
  (TexHierarchyPhysicalAlphabetPrepControlMaterial⊕Q)⊕(TexHierarchyPhysicalRigUniversalControlMaterial⊕Bool)

/-- Fixed table for arbitrary ready unary clock maker. The
only additional row is the empty/nonempty test, so invalid
inputs, too, pass through the same measured clocked rig. -/
def texHierarchyPhysicalAlphabetDiagonalTableMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp):
    TexHierarchyOrdinaryTableMaterial (p+14) (Fin 2⊕TexHierarchyPhysicalAlphabetPhaseControlMaterial Q) (TexHierarchyPhysicalClockAlphabetMaterial Γ):=
  fun q xs=>match q with
  | .inl j=>
    if j=0 then
      if (xs (texHierarchyPhysicalAlphabetInputSourceMaterial p)).2.2=none then ⟨.inl 1,xs,fun _=>.stay⟩
      else ⟨.inr (.inl (.inl (.inl 0))),xs,fun _=>.stay⟩
    else ⟨q,xs,fun _=>.stay⟩
  | .inr st=>
    let row:=texHierarchyPhysicalAlphabetPhaseMaterial g gp C st xs
    ⟨.inr row.state,row.write,row.move⟩

def texHierarchyPhysicalAlphabetDiagonalAnswerMaterial {Q : Type}
    (q : Fin 2⊕TexHierarchyPhysicalAlphabetPhaseControlMaterial Q):Option Bool:=
  match q with
  | .inl j=>if j=1 then some false else none
  | .inr (.inr (.inr verdict))=>some verdict
  | _=>none

theorem texHierarchyPhysicalAlphabetDiagonalPhaseReplayMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp)
    (c : TexHierarchyOrdinaryConfigurationMaterial (p+14) (TexHierarchyPhysicalAlphabetPhaseControlMaterial Q) (TexHierarchyPhysicalClockAlphabetMaterial Γ)) (t : Nat):
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C)) t
      (texHierarchyOrdinaryRetagMaterial Sum.inr c)=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetPhaseMaterial g gp C)) t c):=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    let next:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetPhaseMaterial g gp C) c
    have one : texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C)
      (texHierarchyOrdinaryRetagMaterial Sum.inr c)=texHierarchyOrdinaryRetagMaterial Sum.inr next:=rfl
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C)) t
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C) (texHierarchyOrdinaryRetagMaterial Sum.inr c))=_
    rw [one]
    exact ih next

/-- Actual verdict STATE is absorbing. An overlay write may
retain/re-author the decoded symbol but does not change
the verdict, so no whole-raw-tape equality is assumed. -/
theorem texHierarchyPhysicalAlphabetDiagonalVerdictStateMaterial {p : Nat} {Q Γ : Type}
    [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp)
    (q : Fin 2⊕TexHierarchyPhysicalAlphabetPhaseControlMaterial Q)
    (xs : Fin (p+14) → TexHierarchyPhysicalClockAlphabetMaterial Γ)
    (b : Bool) (answer : texHierarchyPhysicalAlphabetDiagonalAnswerMaterial q=some b):
    (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C q xs).state=q:=by
  cases q with
  | inl j=>
    have values : ∀ i:Fin 2,i=0∨i=1:=by decide
    rcases values j with eq|eq
    · subst j;contradiction
    · subst j;rfl
  | inr q=>
    cases q with
    | inl _=>contradiction
    | inr q=>
      cases q with
      | inl _=>contradiction
      | inr verdict=>rfl

theorem texHierarchyPhysicalAlphabetDiagonalVerdictStableMaterial {p : Nat} {Q Γ : Type}
    [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp)
    (c : TexHierarchyOrdinaryConfigurationMaterial (p+14) (Fin 2⊕TexHierarchyPhysicalAlphabetPhaseControlMaterial Q)
      (TexHierarchyPhysicalClockAlphabetMaterial Γ))
    (b : Bool) (answer : texHierarchyPhysicalAlphabetDiagonalAnswerMaterial c.state=some b) (n : Nat):
    (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C)) n c).state=c.state:=by
  induction n generalizing c with
  | zero=>rfl
  | succ n ih=>
    let next:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C) c
    have one : next.state=c.state:=
      texHierarchyPhysicalAlphabetDiagonalVerdictStateMaterial g gp C c.state (texHierarchyOrdinaryScanMaterial c) b answer
    have nextAnswer : texHierarchyPhysicalAlphabetDiagonalAnswerMaterial next.state=some b:=by rw [one];exact answer
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
      (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C)) n next).state=c.state
    exact (ih next nextAnswer).trans one

end TwoTapes.Physical.Preparation
