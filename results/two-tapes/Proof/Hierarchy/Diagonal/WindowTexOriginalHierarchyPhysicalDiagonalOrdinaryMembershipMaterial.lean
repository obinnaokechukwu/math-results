module
public import WindowTexOriginalHierarchyOrdinaryLanguageClassMaterial
public import WindowTexOriginalHierarchyPhysicalDiagonalStableMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The very same actual D26 table as an ordinary finite
multitape DT witness, with its native exact state and
alphabet encodings. -/
def texHierarchyPhysicalDiagonalOrdinaryDeciderMaterial : TexHierarchyOrdinaryDeciderMaterial where
  p:=26
  Q:=Fin 2⊕TexHierarchyPhysicalDiagonalPhaseControlMaterial
  Γ:=Option Bool
  stateCode:=texHierarchyPhysicalDiagonalControllerFiniteMaterial
  symbolCode:=texHierarchyPhysicalDiagonalAlphabetFiniteMaterial
  input:=0
  table:=texHierarchyPhysicalDiagonalTableMaterial
  entry:=.inl 0
  blank:=none
  zero:=some false
  one:=some true
  zeroNeOne:=by decide
  blankNeZero:=by decide
  blankNeOne:=by decide
  answer:=texHierarchyPhysicalDiagonalAnswerMaterial

theorem texHierarchyPhysicalDiagonalOrdinaryColdMaterial (bits : List Bool):
    texHierarchyOrdinaryDeciderColdMaterial texHierarchyPhysicalDiagonalOrdinaryDeciderMaterial bits=
      texHierarchyPhysicalDiagonalColdMaterial bits:=by
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · rfl
  · funext z
    rcases z with ⟨i,z⟩
    change Fin 26 at i
    change (if i=0∧0≤z then match bits[z.toNat]? with
      | none=>none
      | some b=>if b then some true else some false
      else none)=if i=0∧0≤z then bits[z.toNat]? else none
    by_cases here : i=0∧0≤z
    · rw [ite_eq_left here,ite_eq_left here]
      cases bits[z.toNat]? with
      | none=>rfl
      | some b=>cases b <;> rfl
    · rw [ite_eq_right here,ite_eq_right here]

/-- Actual first-halt ordinary D26 run and uniform physical
integer-clock budget, all words, including the empty word.
The first halting time is extracted from the actual
absorbing verdict, not equated with the chosen total budget. -/
theorem texHierarchyPhysicalDiagonalOrdinaryFirstHaltMaterial (bits : List Bool):
    ∃ t≤texHierarchyPhysicalDiagonalBudgetMaterial bits.length,
      TexHierarchyOrdinaryFirstHaltMaterial texHierarchyPhysicalDiagonalOrdinaryDeciderMaterial bits t
        (texHierarchyPhysicalDiagonalLanguageMaterial bits):=by
  let D:=texHierarchyPhysicalDiagonalOrdinaryDeciderMaterial
  have absorbing : ∀ (c : TexHierarchyOrdinaryConfigurationMaterial D.p D.Q D.Γ) b,D.answer c.state=some b →
      ∀ n,D.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial D.table) n c).state=some b:=by
    intro c b answer n
    change texHierarchyPhysicalDiagonalAnswerMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial) n c).state=some b
    rw [texHierarchyPhysicalDiagonalVerdictStableMaterial c b answer n]
    exact answer
  have reached : D.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial D.table)
      (texHierarchyPhysicalDiagonalBudgetMaterial bits.length) (texHierarchyOrdinaryDeciderColdMaterial D bits)).state=
        some (texHierarchyPhysicalDiagonalLanguageMaterial bits):=by
    rw [texHierarchyPhysicalDiagonalOrdinaryColdMaterial]
    exact texHierarchyPhysicalDiagonalLanguageExactMaterial bits
  exact texHierarchyOrdinaryFirstHaltFromVerdictMaterial D absorbing bits
    (texHierarchyPhysicalDiagonalBudgetMaterial bits.length) (texHierarchyPhysicalDiagonalLanguageMaterial bits) reached

theorem texHierarchyPhysicalDiagonalOrdinaryDTMembershipMaterial :
    TexHierarchyOrdinaryDTMaterial (fun n=>n*texHierarchyClockLambdaMaterial n) texHierarchyPhysicalDiagonalLanguageMaterial:=by
  refine ⟨texHierarchyPhysicalDiagonalOrdinaryDeciderMaterial,500014,1,?_,?_⟩
  · intro bits
    obtain ⟨t,_bound,first⟩:=texHierarchyPhysicalDiagonalOrdinaryFirstHaltMaterial bits
    exact ⟨t,first⟩
  · intro bits positive
    obtain ⟨t,bound,first⟩:=texHierarchyPhysicalDiagonalOrdinaryFirstHaltMaterial bits
    refine ⟨t,?_,first⟩
    have one : 1≤texHierarchyClockLambdaMaterial bits.length:=(texHierarchyClockLambdaExactMaterial bits.length).1
    have fuel : 1≤bits.length*texHierarchyClockLambdaMaterial bits.length:=by
      have h:=Nat.mul_le_mul_left bits.length one
      omega
    unfold texHierarchyPhysicalDiagonalBudgetMaterial at bound
    change t≤500014*(bits.length*texHierarchyClockLambdaMaterial bits.length)
    omega

end TwoTapes.Physical.Preparation
