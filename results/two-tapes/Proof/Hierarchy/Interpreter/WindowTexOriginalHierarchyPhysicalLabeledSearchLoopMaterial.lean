module
public import WindowTexOriginalHierarchyPhysicalLabeledSearchRejectMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Fixed sequential table scanner. A rejected row's first
actual payload-complete state performs one stationery echo
instruction to reset the finite row control. The next
description position was physically reached by five skips, not
by a numeric seek. Matching rows never take the reset route. -/
def texHierarchyPhysicalLabeledSearchLoopTableMaterial :
    TexHierarchyOrdinaryTableMaterial 4 TexHierarchyPhysicalLabeledSearchRowControlMaterial (Option Bool):=
  fun st xs=>match st with
    | .inl _=>texHierarchyPhysicalLabeledSearchRowTableMaterial st xs
    | .inr q=>if q=5 then ⟨.inl (.inl (true,.inl 0)),xs,fun _=>.stay⟩
              else texHierarchyPhysicalLabeledSearchRowTableMaterial st xs

theorem texHierarchyPhysicalLabeledSearchLoopLiveMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalLabeledSearchRowControlMaterial (Option Bool))
    (live : c.state≠.inr 5):
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial c=
      texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial c :=by
  have row : texHierarchyPhysicalLabeledSearchLoopTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=
      texHierarchyPhysicalLabeledSearchRowTableMaterial c.state (texHierarchyOrdinaryScanMaterial c):=by
    cases state : c.state with
    | inl q=>rfl
    | inr q=>
      have neq : q≠5:=by
        intro equal
        exact live (by rw [state,equal])
      simp [texHierarchyPhysicalLabeledSearchLoopTableMaterial,neq]
  unfold texHierarchyOrdinaryStepMaterial
  rw [row]

theorem texHierarchyPhysicalLabeledSearchLoopResetMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalLabeledSearchRowControlMaterial (Option Bool))
    (done : c.state=.inr 5):
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial c=
      ⟨.inl (.inl (true,.inl 0)),c.heads,c.tape⟩ :=by
  have row : texHierarchyPhysicalLabeledSearchLoopTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨.inl (.inl (true,.inl 0)),texHierarchyOrdinaryScanMaterial c,fun _=>.stay⟩:=by
    rw [done]
    simp [texHierarchyPhysicalLabeledSearchLoopTableMaterial]
  have exactStep:=texHierarchyOrdinaryEchoMoveStepMaterial
    texHierarchyPhysicalLabeledSearchLoopTableMaterial c (.inl (.inl (true,.inl 0))) _ row
  rw [exactStep]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · funext i
    exact Int.add_zero _
  · rfl

/-- Before the actual row's first completed rejected payload,
the cyclic scanner has exactly the same physical prefixes as
the already measured single-row table. -/
theorem texHierarchyPhysicalLabeledSearchLoopPrefixMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalLabeledSearchRowControlMaterial (Option Bool))
    (t : Nat)
    (first : ∀ j<t,(texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial) j c).state≠.inr 5):
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial) t c=
      texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial) t c :=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    have live : c.state≠.inr 5:=first 0 (Nat.zero_lt_succ _)
    have rest : ∀ j<t,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial)
        j (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial c)).state≠.inr 5:=
      fun j hj=>first (j+1) (Nat.succ_lt_succ hj)
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial) t
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial c)=_
    rw [texHierarchyPhysicalLabeledSearchLoopLiveMaterial c live]
    exact ih (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial c) rest

/-- Cross exactly one rejected row and its real reset. The
cyclic scanner resumes its initial row mode at the attained
physical next-row heads, with unchanged tape addresses. -/
theorem texHierarchyPhysicalLabeledSearchLoopRejectedCutMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalLabeledSearchRowControlMaterial (Option Bool))
    (paid : Nat)
    (first : ∀ j<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial)
       j c).state≠.inr 5)
    (done : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial)
      paid c).state=.inr 5):
    let reached:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial) paid c
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial) (paid+1) c=
      ⟨.inl (.inl (true,.inl 0)),reached.heads,reached.tape⟩ :=by
  intro reached
  rw [texHierarchyPrimitiveRunLastStepMaterial,texHierarchyPhysicalLabeledSearchLoopPrefixMaterial c paid first]
  exact texHierarchyPhysicalLabeledSearchLoopResetMaterial reached done

end TwoTapes.Physical.Preparation
