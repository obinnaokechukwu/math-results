module
public import WindowTexOriginalHierarchyLabeledTableLookupMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texHierarchyLabeledTableLookupFieldsMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (state : Fin q) (scan : Fin 2 → Fin a):
    let key:=(state.val,(scan 0).val,(scan 1).val)
    texHierarchyLabeledLookupMaterial key (texHierarchyLabeledTableRowsMaterial T)=
      some (texHierarchyTwoTapeInstructionFieldsMaterial (T state scan)) :=by
  intro key
  let e:=texHierarchyTwoTapeRowIndexEquivMaterial q a
  let payload:=texHierarchyTwoTapeInstructionFieldsMaterial (T state scan)
  let idx:=e (state,scan 0,scan 1)
  have present : (key,payload)∈texHierarchyLabeledTableRowsMaterial T :=by
    unfold texHierarchyLabeledTableRowsMaterial
    apply List.mem_ofFn.mpr
    refine ⟨idx,?_⟩
    change (((e.symm (e (state,scan 0,scan 1))).1.val,
      (e.symm (e (state,scan 0,scan 1))).2.1.val,(e.symm (e (state,scan 0,scan 1))).2.2.val),
      texHierarchyTwoTapeInstructionFieldsMaterial (T (e.symm (e (state,scan 0,scan 1))).1
        (texHierarchyTwoTapeScanPairMaterial (e.symm (e (state,scan 0,scan 1))).2.1
          (e.symm (e (state,scan 0,scan 1))).2.2)))=(key,payload)
    rw [e.symm_apply_apply,texHierarchyTwoTapeScanPairExactMaterial]
  have unique : ∀ row∈texHierarchyLabeledTableRowsMaterial T,row.1=key → row.2=payload:=by
    intro row member selected
    unfold texHierarchyLabeledTableRowsMaterial at member
    obtain ⟨i,eq⟩:=List.mem_ofFn.mp member
    let triple:=e.symm i
    have rowEq : ((triple.1.val,triple.2.1.val,triple.2.2.val),
        texHierarchyTwoTapeInstructionFieldsMaterial (T triple.1 (texHierarchyTwoTapeScanPairMaterial triple.2.1 triple.2.2)))=row:=eq
    have keyEq : (triple.1.val,triple.2.1.val,triple.2.2.val)=key:=(congrArg Prod.fst rowEq).trans selected
    have stateEq : triple.1=state:=Fin.ext (congrArg Prod.fst keyEq)
    have leftEq : triple.2.1=scan 0:=Fin.ext (congrArg (fun z=>z.2.1) keyEq)
    have rightEq : triple.2.2=scan 1:=Fin.ext (congrArg (fun z=>z.2.2) keyEq)
    rw [←rowEq]
    change texHierarchyTwoTapeInstructionFieldsMaterial (T triple.1 (texHierarchyTwoTapeScanPairMaterial triple.2.1 triple.2.2))=payload
    rw [stateEq,leftEq,rightEq,texHierarchyTwoTapeScanPairExactMaterial]
  exact texHierarchyLabeledLookupPresentMaterial key payload (texHierarchyLabeledTableRowsMaterial T) present unique

end TwoTapes.Physical.Preparation
