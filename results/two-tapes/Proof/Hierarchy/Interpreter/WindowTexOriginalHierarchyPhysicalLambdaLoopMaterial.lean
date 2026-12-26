module
public import WindowTexOriginalHierarchyPhysicalLambdaTrialCustodyMaterial
public import WindowTexOriginalHierarchyPhysicalLambdaRecoveryMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

abbrev TexHierarchyPhysicalLambdaTrialControlMaterial:=TexHierarchyPhysicalLambdaProductsControlMaterial⊕Fin 4
abbrev TexHierarchyPhysicalLambdaLoopControlMaterial:=TexHierarchyPhysicalLambdaTrialControlMaterial⊕TexHierarchyPhysicalLambdaRecoveryControlMaterial

/-- A physical false comparison (control 2) opens the actual
candidate recovery; the successful comparison (control 1)
remains a stable answer. -/
def texHierarchyPhysicalLambdaLoopRejectGateMaterial (st : TexHierarchyPhysicalLambdaTrialControlMaterial):
    Option TexHierarchyPhysicalLambdaRecoveryControlMaterial:=
  match st with
  | .inl _=>none
  | .inr q=>if q=2 then some (.inl (.inl (.inl 0))) else none

def texHierarchyPhysicalLambdaLoopRoundTableMaterial :
    TexHierarchyOrdinaryTableMaterial 6 TexHierarchyPhysicalLambdaLoopControlMaterial (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalLambdaTrialTableMaterial
    texHierarchyPhysicalLambdaRecoveryTableMaterial texHierarchyPhysicalLambdaLoopRejectGateMaterial

/-- The exact fixed candidate selector table. A completed recovery
resets the finite trial control by one real stationary echo row.
All other rows are the literal physical product/compare/recovery
banks. No candidate number appears in the control. -/
def texHierarchyPhysicalLambdaLoopTableMaterial :
    TexHierarchyOrdinaryTableMaterial 6 TexHierarchyPhysicalLambdaLoopControlMaterial (Option Bool):=
  fun st xs=>match st with
    | .inr (.inr (.inr (.inr q)))=>
      if q=2 then ⟨.inl (.inl (.inl (.inl 0))),xs,fun _=>.stay⟩
      else texHierarchyPhysicalLambdaLoopRoundTableMaterial st xs
    | _=>texHierarchyPhysicalLambdaLoopRoundTableMaterial st xs

/-- Characterization of a loop row away from the actual full
recovery terminal. Explicit constructor case analysis avoids
requiring a global equality oracle for large nested control
products. -/
theorem texHierarchyPhysicalLambdaLoopLiveMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 6 TexHierarchyPhysicalLambdaLoopControlMaterial (Option Bool))
    (live : c.state≠.inr (.inr (.inr (.inr 2)))):
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial c=
      texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial c :=by
  have row : texHierarchyPhysicalLambdaLoopTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=
      texHierarchyPhysicalLambdaLoopRoundTableMaterial c.state (texHierarchyOrdinaryScanMaterial c):=by
    cases st : c.state with
    | inl _=>rfl
    | inr recovery=>
      cases recovery with
      | inl _=>rfl
      | inr rem=>
        cases rem with
        | inl _=>rfl
        | inr rem=>
          cases rem with
          | inl _=>rfl
          | inr q=>
            have neq : q≠2:=by intro eq;exact live (by rw [st,eq])
            simp [texHierarchyPhysicalLambdaLoopTableMaterial,neq]
  unfold texHierarchyOrdinaryStepMaterial
  rw [row]

theorem texHierarchyPhysicalLambdaLoopResetMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 6 TexHierarchyPhysicalLambdaLoopControlMaterial (Option Bool))
    (done : c.state=.inr (.inr (.inr (.inr 2)))):
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial c=
      ⟨.inl (.inl (.inl (.inl 0))),c.heads,c.tape⟩ :=by
  have row : texHierarchyPhysicalLambdaLoopTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨.inl (.inl (.inl (.inl 0))),texHierarchyOrdinaryScanMaterial c,fun _=>.stay⟩:=by
    rw [done]
    rfl
  have actual:=texHierarchyOrdinaryEchoMoveStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial c
    (.inl (.inl (.inl (.inl 0)))) _ row
  rw [actual]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · funext i;exact Int.add_zero _
  · rfl

theorem texHierarchyPhysicalLambdaLoopPrefixMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 6 TexHierarchyPhysicalLambdaLoopControlMaterial (Option Bool))
    (t : Nat)
    (first : ∀ j<t,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial) j c).state≠
        .inr (.inr (.inr (.inr 2)))):
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial) t c=
      texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial) t c :=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    have live : c.state≠.inr (.inr (.inr (.inr 2))):=first 0 (Nat.zero_lt_succ _)
    have rest : ∀ j<t,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial)
        j (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial c)).state≠.inr (.inr (.inr (.inr 2))):=
      fun j hj=>first (j+1) (Nat.succ_lt_succ hj)
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial) t
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial c)=_
    rw [texHierarchyPhysicalLambdaLoopLiveMaterial c live]
    exact ih (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial c) rest

theorem texHierarchyPhysicalLambdaLoopRecoveredCutMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 6 TexHierarchyPhysicalLambdaLoopControlMaterial (Option Bool))
    (paid : Nat)
    (first : ∀ j<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial) j c).state≠
      .inr (.inr (.inr (.inr 2))))
    (done : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial) paid c).state=
      .inr (.inr (.inr (.inr 2)))):
    let reached:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopRoundTableMaterial) paid c
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLambdaLoopTableMaterial) (paid+1) c=
      ⟨.inl (.inl (.inl (.inl 0))),reached.heads,reached.tape⟩ :=by
  intro reached
  rw [texHierarchyPrimitiveRunLastStepMaterial,texHierarchyPhysicalLambdaLoopPrefixMaterial c paid first]
  exact texHierarchyPhysicalLambdaLoopResetMaterial reached done

end TwoTapes.Physical.Preparation
