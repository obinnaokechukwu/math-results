module
public import WindowTexOriginalHierarchyPhysicalDescriptionValidatorFieldsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Every actual typed finite machine row obeys all eight
literal grammar field bounds. State identifiers are unary
naturals; the four actual symbol fields fit a; both motions
are the actual finite three-value codes. -/
theorem texHierarchyPhysicalTypedDescriptionRowValidMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (row : TexHierarchyLabeledRowMaterial)
    (member : row∈texHierarchyLabeledTableRowsMaterial T):
    TexHierarchyPhysicalValidatedFieldsMaterial a 0 (texHierarchyLabeledRowFieldsMaterial row) ∧
    texHierarchyDescriptionValidatorFieldsNextMaterial 0 (texHierarchyLabeledRowFieldsMaterial row)=0:=by
  unfold texHierarchyLabeledTableRowsMaterial at member
  obtain ⟨i,eq⟩:=List.mem_ofFn.mp member
  let triple:=(texHierarchyTwoTapeRowIndexEquivMaterial q a).symm i
  let r:=T triple.1 (texHierarchyTwoTapeScanPairMaterial triple.2.1 triple.2.2)
  have rowEq : ((triple.1.val,triple.2.1.val,triple.2.2.val),texHierarchyTwoTapeInstructionFieldsMaterial r)=row:=eq
  rw [←rowEq]
  let fields:=[triple.1.val,triple.2.1.val,triple.2.2.val,r.state.val,(r.write 0).val,(r.write 1).val,
    (texActualOriginalMotionFinEquivMaterial (r.move 0)).val,(texActualOriginalMotionFinEquivMaterial (r.move 1)).val]
  change TexHierarchyPhysicalValidatedFieldsMaterial a 0 fields ∧ texHierarchyDescriptionValidatorFieldsNextMaterial 0 fields=0
  have step0 : texHierarchyDescriptionFieldNextMaterial 0=1:=by decide
  have step1 : texHierarchyDescriptionFieldNextMaterial 1=2:=by decide
  have step2 : texHierarchyDescriptionFieldNextMaterial 2=3:=by decide
  have step3 : texHierarchyDescriptionFieldNextMaterial 3=4:=by decide
  have step4 : texHierarchyDescriptionFieldNextMaterial 4=5:=by decide
  have step5 : texHierarchyDescriptionFieldNextMaterial 5=6:=by decide
  have step6 : texHierarchyDescriptionFieldNextMaterial 6=7:=by decide
  have step7 : texHierarchyDescriptionFieldNextMaterial 7=0:=by decide
  have bounded : ∀ j:Fin 8,texHierarchyDescriptionFieldBoundedMaterial j=true↔
      j=1∨j=2∨j=4∨j=5:=by decide
  have motions : ∀ j:Fin 8,texHierarchyDescriptionFieldMotionMaterial j=true↔j=6∨j=7:=by decide
  refine ⟨?_,?_⟩
  · dsimp [fields]
    simp only [TexHierarchyPhysicalValidatedFieldsMaterial,step0,step1,step2,step3,step4,step5,step6,bounded,motions]
    have l:=triple.2.1.isLt
    have r0:=(r.write 0).isLt
    have r1:=(r.write 1).isLt
    have rght:=triple.2.2.isLt
    have m0:=(texActualOriginalMotionFinEquivMaterial (r.move 0)).isLt
    have m1:=(texActualOriginalMotionFinEquivMaterial (r.move 1)).isLt
    simp_all
    exact ⟨Nat.le_of_lt_succ (texActualOriginalMotionFinEquivMaterial (r.move 0)).isLt,
      Nat.le_of_lt_succ (texActualOriginalMotionFinEquivMaterial (r.move 1)).isLt⟩
  · dsimp [fields]
    simp only [texHierarchyDescriptionValidatorFieldsNextMaterial,step0,step1,step2,step3,step4,step5,step6,step7]

theorem texHierarchyPhysicalTypedDescriptionRowsValidMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)):
    TexHierarchyPhysicalValidatedFieldsMaterial a 0 (texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T)) ∧
    texHierarchyDescriptionValidatorFieldsNextMaterial 0 (texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T))=0:=by
  have all : ∀ row∈texHierarchyLabeledTableRowsMaterial T,
      TexHierarchyPhysicalValidatedFieldsMaterial a 0 (texHierarchyLabeledRowFieldsMaterial row) ∧
      texHierarchyDescriptionValidatorFieldsNextMaterial 0 (texHierarchyLabeledRowFieldsMaterial row)=0:=
    fun row mem=>texHierarchyPhysicalTypedDescriptionRowValidMaterial T row mem
  generalize texHierarchyLabeledTableRowsMaterial T=rows at all ⊢
  induction rows with
  | nil=>exact ⟨True.intro,rfl⟩
  | cons r rows ih=>
    have first:=all r List.mem_cons_self
    obtain ⟨tailValid,tailNext⟩:=ih (fun row mem=>all row (List.mem_cons_of_mem r mem))
    change TexHierarchyPhysicalValidatedFieldsMaterial a 0 (texHierarchyLabeledRowFieldsMaterial r++texHierarchyLabeledRowsFieldsMaterial rows) ∧
      texHierarchyDescriptionValidatorFieldsNextMaterial 0 (texHierarchyLabeledRowFieldsMaterial r++texHierarchyLabeledRowsFieldsMaterial rows)=0
    rw [texHierarchyDescriptionValidatorAppendNextMaterial,first.2]
    refine ⟨?_,tailNext⟩
    apply (texHierarchyDescriptionValidatorAppendValidMaterial a _ _ 0).mpr
    rw [first.2]
    exact ⟨first.1,tailValid⟩

end TwoTapes.Physical.Preparation
