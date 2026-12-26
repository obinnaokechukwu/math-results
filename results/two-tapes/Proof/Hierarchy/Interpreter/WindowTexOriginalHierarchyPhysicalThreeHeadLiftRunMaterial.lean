module
public import WindowTexOriginalHierarchyPhysicalThreeHeadLiftRowsMaterial
public import WindowTexOriginalHierarchyPrimitiveClockMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The selected physical triple projection is the same actual
primitive run for every clock t. Every unrelated physical tape
and head has full bytewise custody throughout those prefixes. -/
theorem texHierarchyThreeHeadLiftRunMaterial {p : Nat} {Q Sym : Type}
    (i0 i1 i2 : Fin p) (apart01 : i0≠i1) (apart02 : i0≠i2) (apart12 : i1≠i2)
    (T : TexHierarchyOrdinaryTableMaterial 3 Q Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym) (t : Nat):
    let out:=texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyThreeHeadLiftTableMaterial i0 i1 i2 T)) t c
    texHierarchyThreeHeadProjectMaterial i0 i1 i2 out=
      texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t
        (texHierarchyThreeHeadProjectMaterial i0 i1 i2 c) ∧
    (∀ i,i≠i0 → i≠i1 → i≠i2 → out.heads i=c.heads i) ∧
    (∀ i,i≠i0 → i≠i1 → i≠i2 → ∀ z,out.tape (i,z)=c.tape (i,z)) :=by
  induction t generalizing c with
  | zero=>exact ⟨rfl,fun _ _ _ _=>rfl,fun _ _ _ _ _=>rfl⟩
  | succ t ih=>
    intro out
    let c1:=texHierarchyOrdinaryStepMaterial (texHierarchyThreeHeadLiftTableMaterial i0 i1 i2 T) c
    obtain ⟨step,stepHeads,stepTape⟩:=texHierarchyThreeHeadLiftStepMaterial i0 i1 i2 apart01 apart02 apart12 T c
    obtain ⟨prior,priorHeads,priorTape⟩:=ih c1
    refine ⟨?_,?_,?_⟩
    · change texHierarchyThreeHeadProjectMaterial i0 i1 i2
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyThreeHeadLiftTableMaterial i0 i1 i2 T)) t c1)=
        texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t
          (texHierarchyOrdinaryStepMaterial T (texHierarchyThreeHeadProjectMaterial i0 i1 i2 c))
      rw [prior,step]
    · intro i left middle right
      exact (priorHeads i left middle right).trans (stepHeads i left middle right)
    · intro i left middle right z
      exact (priorTape i left middle right z).trans (stepTape i left middle right z)

end TwoTapes.Physical.Preparation
