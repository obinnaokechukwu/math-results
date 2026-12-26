module
public import WindowTexOriginalHierarchyPhysicalDiagonalColdTotalMaterial
public import WindowTexOriginalHierarchyPhysicalIndexedEchoRowMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

theorem texHierarchyPhysicalDiagonalRigInverseMaterial :
    ∀ i j,texHierarchyPhysicalDiagonalRigGetMaterial i=some j → texHierarchyPhysicalDiagonalRigPutMaterial j=i:=by decide

/-- Actual verdict-producing terminal rows of the fixed D
physically echo every scanned word and park all heads. -/
theorem texHierarchyPhysicalDiagonalVerdictRowMaterial
    (q : Fin 2⊕TexHierarchyPhysicalDiagonalPhaseControlMaterial) (xs : Fin 26 → Option Bool)
    (b : Bool) (answer : texHierarchyPhysicalDiagonalAnswerMaterial q=some b):
    texHierarchyPhysicalDiagonalTableMaterial q xs=⟨q,xs,fun _=>.stay⟩:=by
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
      | inr verdict=>
        have localEcho : texHierarchyPhysicalRigClockedTableMaterial (.inr verdict)
            (fun j=>xs (texHierarchyPhysicalDiagonalRigPutMaterial j))=
            ⟨.inr verdict,fun j=>xs (texHierarchyPhysicalDiagonalRigPutMaterial j),fun _=>.stay⟩:=rfl
        have row : texHierarchyPhysicalDiagonalRigBankMaterial (.inr verdict) xs=
            ⟨.inr verdict,xs,fun _=>.stay⟩:=
          texHierarchyPhysicalIndexedEchoRowMaterial texHierarchyPhysicalDiagonalRigPutMaterial
            texHierarchyPhysicalDiagonalRigGetMaterial texHierarchyPhysicalDiagonalRigChartMaterial
            texHierarchyPhysicalDiagonalRigInverseMaterial texHierarchyPhysicalRigClockedTableMaterial
            (.inr verdict) xs localEcho
        have phase : texHierarchyPhysicalDiagonalPhaseTableMaterial (.inr (.inr verdict)) xs=
            ⟨.inr (.inr verdict),xs,fun _=>.stay⟩:=by
          unfold texHierarchyPhysicalDiagonalPhaseTableMaterial texHierarchyOrdinaryPhaseTableMaterial
          dsimp only
          rw [row]
        unfold texHierarchyPhysicalDiagonalTableMaterial
        dsimp only
        rw [phase]

theorem texHierarchyPhysicalDiagonalVerdictStableMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 26 (Fin 2⊕TexHierarchyPhysicalDiagonalPhaseControlMaterial) (Option Bool))
    (b : Bool) (answer : texHierarchyPhysicalDiagonalAnswerMaterial c.state=some b) (n : Nat):
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial) n c=c:=by
  have one : texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial c=c:=
    texHierarchyOrdinaryEchoRetagStepMaterial _ c c.state (texHierarchyPhysicalDiagonalVerdictRowMaterial c.state (texHierarchyOrdinaryScanMaterial c) b answer)
  induction n with
  | zero=>rfl
  | succ n ih=>
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial) n
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial c)=c
    rw [one,ih]

/-- A single total language, defined at a uniform actual
physical budget of the same literal fixed table. -/
def texHierarchyPhysicalDiagonalLanguageMaterial (bits : List Bool):Bool :=
  let c:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial)
    (texHierarchyPhysicalDiagonalBudgetMaterial bits.length) (texHierarchyPhysicalDiagonalColdMaterial bits)
  (texHierarchyPhysicalDiagonalAnswerMaterial c.state).getD false

theorem texHierarchyPhysicalDiagonalLanguageExactMaterial (bits : List Bool):
    texHierarchyPhysicalDiagonalAnswerMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial)
        (texHierarchyPhysicalDiagonalBudgetMaterial bits.length) (texHierarchyPhysicalDiagonalColdMaterial bits)).state=
      some (texHierarchyPhysicalDiagonalLanguageMaterial bits):=by
  obtain ⟨paid,within,verdict,answer⟩:=texHierarchyPhysicalDiagonalColdTotalMaterial bits
  let T:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial
  let c:=texHierarchyPhysicalDiagonalColdMaterial bits
  let mid:=texHierarchyPrimitiveRunMaterial T paid c
  let budget:=texHierarchyPhysicalDiagonalBudgetMaterial bits.length
  let later:=budget-paid
  have clock : budget=paid+later:=by dsimp [later];omega
  have same : texHierarchyPrimitiveRunMaterial T budget c=mid:=by
    rw [clock,texHierarchyPrimitiveRunAppendMaterial]
    exact texHierarchyPhysicalDiagonalVerdictStableMaterial mid verdict answer later
  have atBudget : texHierarchyPhysicalDiagonalAnswerMaterial (texHierarchyPrimitiveRunMaterial T budget c).state=some verdict:=by rw [same];exact answer
  unfold texHierarchyPhysicalDiagonalLanguageMaterial
  change texHierarchyPhysicalDiagonalAnswerMaterial (texHierarchyPrimitiveRunMaterial T budget c).state=
    some ((texHierarchyPhysicalDiagonalAnswerMaterial (texHierarchyPrimitiveRunMaterial T budget c).state).getD false)
  rw [atBudget]
  rfl

end TwoTapes.Physical.Preparation
