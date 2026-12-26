module
public import WindowTexOriginalHierarchyPhysicalLabeledSearchMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The payload selected by the genuine logical labeled search
is physically present at the actual search offset in the loaded
description chart. This is the readback needed by the actual
same-run payload copier, not a separate table oracle. -/
theorem texHierarchyPhysicalLabeledSearchPayloadChartMaterial
    (tape : Int→Option Bool) (start : Int)
    (key : TexHierarchyLabeledKeyMaterial) (rows : List TexHierarchyLabeledRowMaterial) (payload : List Nat)
    (lookup : texHierarchyLabeledLookupMaterial key rows=some payload)
    (loaded : TexHierarchyUnaryFieldsTapeChartMaterial tape start (texHierarchyLabeledRowsFieldsMaterial rows)):
    TexHierarchyUnaryFieldsTapeChartMaterial tape
      (start+Int.ofNat (texHierarchyPhysicalLabeledSearchOffsetMaterial key rows)) payload :=by
  induction rows generalizing start with
  | nil=>simp [texHierarchyLabeledLookupMaterial] at lookup
  | cons row tail ih=>
    change TexHierarchyUnaryFieldsTapeChartMaterial tape start
      (texHierarchyLabeledRowFieldsMaterial row++texHierarchyLabeledRowsFieldsMaterial tail) at loaded
    obtain ⟨rowChart,tailChart⟩:=(texHierarchyUnaryFieldsChartAppendMaterial tape start
      (texHierarchyLabeledRowFieldsMaterial row) (texHierarchyLabeledRowsFieldsMaterial tail)).mp loaded
    by_cases hit : row.1=key
    · rw [texHierarchyLabeledLookupMaterial,ite_eq_left hit] at lookup
      have same : row.2=payload:=Option.some.inj lookup
      rw [texHierarchyPhysicalLabeledSearchOffsetMaterial,ite_eq_left hit]
      change TexHierarchyUnaryFieldsTapeChartMaterial tape start ([row.1.1,row.1.2.1,row.1.2.2]++row.2) at rowChart
      have field:=(texHierarchyUnaryFieldsChartAppendMaterial tape start [row.1.1,row.1.2.1,row.1.2.2] row.2).mp rowChart
      rw [←same]
      exact field.2
    · rw [texHierarchyLabeledLookupMaterial,ite_eq_right hit] at lookup
      have actual:=ih (start+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial (texHierarchyLabeledRowFieldsMaterial row))) lookup tailChart
      rw [texHierarchyPhysicalLabeledSearchOffsetMaterial,ite_eq_right hit]
      have address : start+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial (texHierarchyLabeledRowFieldsMaterial row)+
          texHierarchyPhysicalLabeledSearchOffsetMaterial key tail)=
          start+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial (texHierarchyLabeledRowFieldsMaterial row))+
            Int.ofNat (texHierarchyPhysicalLabeledSearchOffsetMaterial key tail):=by
        simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
      rw [address]
      exact actual

/-- The actual fixed sequential search on a complete physically
loaded typed finite machine table reaches the actual encoded
payload of its current ordinary instruction. Both finite
state/symbol keys and the decoded payload are the original
table row, and the physical chart supplies the successful
payload's true cells at the attained head. -/
theorem texHierarchyPhysicalTypedTableSearchMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (state : Fin q) (scan : Fin 2→Fin a)
    (c : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalKeyCarryControlMaterial (Option Bool))
    (mode : c.state=(true,.inl 0))
    (loaded : ∀ i<(texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)).length,
      c.tape (0,c.heads 0+Int.ofNat i)=(texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T))[i]?)
    (key0 : ∀ j<state.val,c.tape (1,c.heads 1+Int.ofNat j)=some true)
    (end0 : c.tape (1,c.heads 1+Int.ofNat state.val)=some false) (home0 : c.tape (1,c.heads 1-1)=none)
    (key1 : ∀ j<(scan 0).val,c.tape (2,c.heads 2+Int.ofNat j)=some true)
    (end1 : c.tape (2,c.heads 2+Int.ofNat (scan 0).val)=some false) (home1 : c.tape (2,c.heads 2-1)=none)
    (key2 : ∀ j<(scan 1).val,c.tape (3,c.heads 3+Int.ofNat j)=some true)
    (end2 : c.tape (3,c.heads 3+Int.ofNat (scan 1).val)=some false) (home2 : c.tape (3,c.heads 3-1)=none):
    let key:=(state.val,(scan 0).val,(scan 1).val)
    let rows:=texHierarchyLabeledTableRowsMaterial T
    let paid:=texHierarchyPhysicalLabeledSearchPaidMaterial key rows
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial) paid
      (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
    out.state=.inl (.inr (.inr (true,.inr (true,2)))) ∧
    (∀ i,i≠0 → out.heads i=c.heads i) ∧ out.tape=c.tape ∧
    ∃ payload,texHierarchyTwoTapeInstructionDecodeMaterial q a payload=some (T state scan) ∧
      TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>out.tape (0,z)) (out.heads 0) payload :=by
  intro key rows paid out
  have actual:=texHierarchyLabeledTableLookupActualMaterial T state scan
  change (texHierarchyLabeledLookupMaterial key rows).bind (texHierarchyTwoTapeInstructionDecodeMaterial q a)=some (T state scan) at actual
  cases found : texHierarchyLabeledLookupMaterial key rows with
  | none=>rw [found] at actual;cases actual
  | some payload=>
    have decode : texHierarchyTwoTapeInstructionDecodeMaterial q a payload=some (T state scan):=by
      rw [found] at actual
      exact actual
    have five : ∀ row∈rows,row.2.length=5:=by
      intro row member
      change row∈texHierarchyLabeledTableRowsMaterial T at member
      unfold texHierarchyLabeledTableRowsMaterial at member
      obtain ⟨i,eq⟩:=List.mem_ofFn.mp member
      rw [←eq]
      rfl
    have chart : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (0,z)) (c.heads 0) (texHierarchyLabeledRowsFieldsMaterial rows):=
      texHierarchyPhysicalLabeledRowsChartMaterial rows _ _ loaded
    obtain ⟨done,head,parked,echo⟩:=texHierarchyPhysicalLabeledSearchMeasuredMaterial rows state.val (scan 0).val (scan 1).val
      payload found five c mode chart key0 end0 home0 key1 end1 home1 key2 end2 home2
    refine ⟨done,parked,echo,payload,decode,?_⟩
    have actualHead : out.heads 0=c.heads 0+Int.ofNat (texHierarchyPhysicalLabeledSearchOffsetMaterial key rows):=head
    have actualTape : out.tape=c.tape:=echo
    rw [actualTape,actualHead]
    exact texHierarchyPhysicalLabeledSearchPayloadChartMaterial _ _ key rows payload found chart

end TwoTapes.Physical.Preparation
