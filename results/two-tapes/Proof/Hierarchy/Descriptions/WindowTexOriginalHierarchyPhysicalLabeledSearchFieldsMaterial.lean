module
public import WindowTexOriginalHierarchyPhysicalUnaryDescriptionChartMaterial
public import WindowTexOriginalHierarchyPhysicalLabeledSearchLoopMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyLabeledRowsFieldsMaterial : List TexHierarchyLabeledRowMaterial→List Nat
  | []=>[]
  | row::tail=>texHierarchyLabeledRowFieldsMaterial row++texHierarchyLabeledRowsFieldsMaterial tail

theorem texHierarchyDescriptionFieldsEncodeAppendMaterial (a b : List Nat):
    texHierarchyDescriptionFieldsEncodeMaterial (a++b)=
      texHierarchyDescriptionFieldsEncodeMaterial a++texHierarchyDescriptionFieldsEncodeMaterial b :=by
  induction a with
  | nil=>rfl
  | cons n ns ih=>
    simp only [List.cons_append,texHierarchyDescriptionFieldsEncodeMaterial,ih,List.append_assoc]

theorem texHierarchyLabeledRowsFieldsEncodeMaterial (rows : List TexHierarchyLabeledRowMaterial):
    texHierarchyDescriptionFieldsEncodeMaterial (texHierarchyLabeledRowsFieldsMaterial rows)=
      texHierarchyLabeledRowsEncodeMaterial rows :=by
  induction rows with
  | nil=>rfl
  | cons row tail ih=>
    simp only [texHierarchyLabeledRowsFieldsMaterial,texHierarchyLabeledRowsEncodeMaterial,
      texHierarchyLabeledRowEncodeMaterial,texHierarchyDescriptionFieldsEncodeAppendMaterial,ih]

/-- A physically loaded finite labeled table supplies the exact
contiguous fields chart used by the actual sequential row scan. -/
theorem texHierarchyPhysicalLabeledRowsChartMaterial (rows : List TexHierarchyLabeledRowMaterial)
    (tape : Int→Option Bool) (start : Int)
    (loaded : ∀ i<(texHierarchyLabeledRowsEncodeMaterial rows).length,
      tape (start+Int.ofNat i)=(texHierarchyLabeledRowsEncodeMaterial rows)[i]?):
    TexHierarchyUnaryFieldsTapeChartMaterial tape start (texHierarchyLabeledRowsFieldsMaterial rows) :=by
  apply texHierarchyPhysicalUnaryDescriptionChartMaterial
  rw [texHierarchyLabeledRowsFieldsEncodeMaterial]
  exact loaded

/-- A known five-field instruction payload admits exactly four
leading fields followed by its fifth actual field. -/
theorem texHierarchyPhysicalFiveFieldsSplitMaterial (fields : List Nat) (five : fields.length=5):
    ∃ front last,fields=front++[last]∧front.length=4 :=by
  cases reverseEq : fields.reverse with
  | nil=>
    have lengthEq:=congrArg List.length reverseEq
    simp [five] at lengthEq
  | cons last tail=>
    have recovered:=congrArg List.reverse reverseEq
    simp only [List.reverse_reverse,List.reverse_cons] at recovered
    have lengthEq:=congrArg List.length reverseEq
    simp only [List.length_reverse,List.length_cons,five] at lengthEq
    have four : tail.reverse.length=4:=by rw [List.length_reverse];omega
    exact ⟨tail.reverse,last,recovered,four⟩

end TwoTapes.Physical.Preparation
