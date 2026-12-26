module
public import WindowTexOriginalHierarchyPhysicalTwoHeadLiftRowsMaterial
public import WindowTexOriginalHierarchyPrimitiveClockMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The selected physical pair projection is the same actual
primitive run for every clock t. Every unrelated physical tape
and head has full bytewise custody throughout those prefixes. -/
theorem texHierarchyTwoHeadLiftRunMaterial {p : Nat} {Q Sym : Type}
    (i0 i1 : Fin p) (apart : i0≠i1)
    (T : TexHierarchyOrdinaryTableMaterial 2 Q Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym) (t : Nat):
    let out:=texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyTwoHeadLiftTableMaterial i0 i1 T)) t c
    texHierarchyTwoHeadProjectMaterial i0 i1 out=
      texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t
        (texHierarchyTwoHeadProjectMaterial i0 i1 c) ∧
    (∀ i,i≠i0 → i≠i1 → out.heads i=c.heads i) ∧
    (∀ i,i≠i0 → i≠i1 → ∀ z,out.tape (i,z)=c.tape (i,z)) :=by
  induction t generalizing c with
  | zero=>exact ⟨rfl,fun _ _ _=>rfl,fun _ _ _ _=>rfl⟩
  | succ t ih=>
    intro out
    let c1:=texHierarchyOrdinaryStepMaterial (texHierarchyTwoHeadLiftTableMaterial i0 i1 T) c
    obtain ⟨step,stepHeads,stepTape⟩:=texHierarchyTwoHeadLiftStepMaterial i0 i1 apart T c
    obtain ⟨prior,priorHeads,priorTape⟩:=ih c1
    refine ⟨?_,?_,?_⟩
    · change texHierarchyTwoHeadProjectMaterial i0 i1
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyTwoHeadLiftTableMaterial i0 i1 T)) t c1)=
        texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t
          (texHierarchyOrdinaryStepMaterial T (texHierarchyTwoHeadProjectMaterial i0 i1 c))
      rw [prior,step]
    · intro i left right
      exact (priorHeads i left right).trans (stepHeads i left right)
    · intro i left right z
      exact (priorTape i left right z).trans (stepTape i left right z)

end TwoTapes.Physical.Preparation
