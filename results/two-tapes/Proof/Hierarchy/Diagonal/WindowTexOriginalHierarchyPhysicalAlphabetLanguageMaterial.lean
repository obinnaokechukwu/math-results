module
public import WindowTexOriginalHierarchyPhysicalAlphabetColdTotalMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalAlphabetLanguageMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp) (bits : List Bool):Bool:=
  let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C))
    (texHierarchyPhysicalAlphabetBudgetMaterial g gp C bits.length) (texHierarchyPhysicalAlphabetDiagonalColdMaterial C.blank p Q bits)
  (texHierarchyPhysicalAlphabetDiagonalAnswerMaterial out.state).getD false

theorem texHierarchyPhysicalAlphabetLanguageAtBudgetMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp)
    (bits : List Bool) (paid : Nat) (b : Bool)
    (within : paid≤texHierarchyPhysicalAlphabetBudgetMaterial g gp C bits.length)
    (answer : texHierarchyPhysicalAlphabetDiagonalAnswerMaterial
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C))
          paid (texHierarchyPhysicalAlphabetDiagonalColdMaterial C.blank p Q bits)).state=some b):
    texHierarchyPhysicalAlphabetDiagonalAnswerMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C))
        (texHierarchyPhysicalAlphabetBudgetMaterial g gp C bits.length)
          (texHierarchyPhysicalAlphabetDiagonalColdMaterial C.blank p Q bits)).state=some b:=by
  let step:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C)
  let c:=texHierarchyPhysicalAlphabetDiagonalColdMaterial C.blank p Q bits
  let mid:=texHierarchyPrimitiveRunMaterial step paid c
  let budget:=texHierarchyPhysicalAlphabetBudgetMaterial g gp C bits.length
  let later:=budget-paid
  have clock : budget=paid+later:=by dsimp [later];omega
  have same : (texHierarchyPrimitiveRunMaterial step budget c).state=mid.state:=by
    rw [clock,texHierarchyPrimitiveRunAppendMaterial]
    exact texHierarchyPhysicalAlphabetDiagonalVerdictStableMaterial g gp C mid b answer later
  change texHierarchyPhysicalAlphabetDiagonalAnswerMaterial (texHierarchyPrimitiveRunMaterial step budget c).state=some b
  rw [same]
  exact answer

theorem texHierarchyPhysicalAlphabetLanguageExactMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp)
    (atLeast : ∀ n,n≤g n) (bits : List Bool):
    texHierarchyPhysicalAlphabetDiagonalAnswerMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C))
        (texHierarchyPhysicalAlphabetBudgetMaterial g gp C bits.length)
        (texHierarchyPhysicalAlphabetDiagonalColdMaterial C.blank p Q bits)).state=
      some (texHierarchyPhysicalAlphabetLanguageMaterial g gp C bits):=by
  obtain ⟨paid,within,b,answer⟩:=texHierarchyPhysicalAlphabetColdTotalMaterial g gp C atLeast bits
  have actual:=texHierarchyPhysicalAlphabetLanguageAtBudgetMaterial g gp C bits paid b within answer
  unfold texHierarchyPhysicalAlphabetLanguageMaterial
  change _=some ((texHierarchyPhysicalAlphabetDiagonalAnswerMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C))
        (texHierarchyPhysicalAlphabetBudgetMaterial g gp C bits.length)
        (texHierarchyPhysicalAlphabetDiagonalColdMaterial C.blank p Q bits)).state).getD false)
  rw [actual]
  rfl

/-- Actual planted description makes the genuine single
fixed measured constructible-clock language diagonal.
There are no input-dependent state tables. -/
theorem texHierarchyPhysicalAlphabetLanguageOppositeMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp)
    (atLeast : ∀ n,n≤g n) {q a : Nat}
    (M : TexHierarchyTwoTapeMachineMaterial q a) (bits suffix : List Bool)
    (prefixEq : bits=List.replicate (texHierarchyCanonicalPhysicalDescriptionMaterial M).length true++false::
      texHierarchyCanonicalPhysicalDescriptionMaterial M++suffix)
    (t : Nat) (b : Bool)
    (first : ∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i
      (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none)
    (answer : M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t
      (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some b)
    (within : let T:=texHierarchyCanonicalMachineTableMaterial M
      ; let payload:=texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)
      ; let fields:=texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T)
      ; texHierarchyPhysicalRigSetupPaidMaterial (a+3) (a+3+1+payload.length) bits.length fields+
        1+((texHierarchyPhysicalInterpreterCostCapMaterial T+3)*(t+2)+2)<g bits.length):
    texHierarchyPhysicalAlphabetLanguageMaterial g gp C bits=(!b):=by
  let n:=bits.length
  have positive : 0<n:=by dsimp [n];rw [prefixEq];simp;omega
  let raw:=texHierarchyPhysicalAlphabetColdRawMaterial C.blank p bits
  obtain ⟨loaded,delimiter,home,cold⟩:=texHierarchyPhysicalAlphabetColdChartMaterial C.blank p bits
  obtain ⟨paid,bill,done⟩:=texHierarchyPhysicalAlphabetPhaseCanonicalMaterial g gp C
    M bits suffix prefixEq raw rfl positive (atLeast n) loaded delimiter home cold (fun _ _=>rfl) (fun _ _ _=>rfl) t b first answer within
  have cost : 1+paid≤texHierarchyPhysicalAlphabetBudgetMaterial g gp C n:=by
    unfold texHierarchyPhysicalAlphabetBudgetMaterial
    change paid≤(C.constant+15)*g n at bill
    rw [Nat.add_mul] at bill ⊢
    omega
  have final : texHierarchyPhysicalAlphabetDiagonalAnswerMaterial
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C))
          (1+paid) (texHierarchyPhysicalAlphabetDiagonalColdMaterial C.blank p Q bits)).state=some (!b):=by
    rw [texHierarchyPhysicalAlphabetDiagonalLaunchMaterial g gp C bits positive paid]
    change texHierarchyPhysicalAlphabetDiagonalAnswerMaterial
      (.inr (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
        (texHierarchyPhysicalAlphabetPhaseMaterial g gp C)) paid _).state)=_
    rw [done];rfl
  have actual:=texHierarchyPhysicalAlphabetLanguageAtBudgetMaterial g gp C bits (1+paid) (!b) cost final
  unfold texHierarchyPhysicalAlphabetLanguageMaterial
  exact congrArg (fun x : Option Bool=>x.getD false) actual

end TwoTapes.Physical.Preparation
