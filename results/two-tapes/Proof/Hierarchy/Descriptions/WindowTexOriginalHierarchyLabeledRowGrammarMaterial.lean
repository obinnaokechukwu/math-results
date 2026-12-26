module
public import WindowTexOriginalHierarchyLabeledTableLookupMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Explicit labels are three ordinary unary fields followed by
the same five ordinary instruction fields. This alternative
valid finite description grammar is used by the physical
sequential table scan; it does not identify it with the earlier
implicit-index description bytes. -/
def texHierarchyLabeledRowFieldsMaterial (row : TexHierarchyLabeledRowMaterial):List Nat:=
  [row.1.1,row.1.2.1,row.1.2.2]++row.2

def texHierarchyLabeledRowEncodeMaterial (row : TexHierarchyLabeledRowMaterial):List Bool:=
  texHierarchyDescriptionFieldsEncodeMaterial (texHierarchyLabeledRowFieldsMaterial row)

def texHierarchyLabeledRowDecodeMaterial (bits : List Bool):Option (TexHierarchyLabeledRowMaterial×List Bool):=
  match texHierarchyDescriptionFieldsDecodeMaterial 8 bits with
  | some (state::left::right::payload,rest)=>some (((state,left,right),payload),rest)
  | _=>none

theorem texHierarchyLabeledRowRoundTripMaterial (row : TexHierarchyLabeledRowMaterial)
    (five : row.2.length=5) (suffix : List Bool):
    texHierarchyLabeledRowDecodeMaterial (texHierarchyLabeledRowEncodeMaterial row++suffix)=some (row,suffix):=by
  have length : (texHierarchyLabeledRowFieldsMaterial row).length=8:=by
    simp [texHierarchyLabeledRowFieldsMaterial,five]
  have parsed:=texHierarchyDescriptionFieldsRoundTripMaterial (texHierarchyLabeledRowFieldsMaterial row) suffix
  rw [length] at parsed
  unfold texHierarchyLabeledRowDecodeMaterial texHierarchyLabeledRowEncodeMaterial
  rw [parsed]
  rcases row with ⟨⟨st,left,right⟩,payload⟩
  rfl

def texHierarchyLabeledRowsEncodeMaterial : List TexHierarchyLabeledRowMaterial→List Bool
  | []=>[]
  | row::tail=>texHierarchyLabeledRowEncodeMaterial row++texHierarchyLabeledRowsEncodeMaterial tail

def texHierarchyLabeledRowsDecodeMaterial : Nat→List Bool→Option (List TexHierarchyLabeledRowMaterial×List Bool)
  | 0,bits=>some ([],bits)
  | n+1,bits=>match texHierarchyLabeledRowDecodeMaterial bits with
    | none=>none
    | some (row,rest)=>match texHierarchyLabeledRowsDecodeMaterial n rest with
      | none=>none
      | some (tail,suffix)=>some (row::tail,suffix)

theorem texHierarchyLabeledRowsRoundTripMaterial (rows : List TexHierarchyLabeledRowMaterial)
    (five : ∀ row∈rows,row.2.length=5) (suffix : List Bool):
    texHierarchyLabeledRowsDecodeMaterial rows.length (texHierarchyLabeledRowsEncodeMaterial rows++suffix)=some (rows,suffix):=by
  induction rows with
  | nil=>rfl
  | cons row tail ih=>
    have rowFive:=five row List.mem_cons_self
    have tailFive : ∀ r∈tail,r.2.length=5:=fun r mem=>five r (List.mem_cons_of_mem row mem)
    simp only [List.length_cons,texHierarchyLabeledRowsEncodeMaterial,List.append_assoc,
      texHierarchyLabeledRowsDecodeMaterial,texHierarchyLabeledRowRoundTripMaterial row rowFive,ih tailFive]

/-- Every actual typed finite table supplies a complete labeled
row block with exactly q*a² entries and five payload fields per
entry. This is a literal binary code, not an external row oracle. -/
theorem texHierarchyLabeledTableEncodeRoundTripMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (suffix : List Bool):
    texHierarchyLabeledRowsDecodeMaterial (q*(a*a))
      (texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)++suffix)=
        some (texHierarchyLabeledTableRowsMaterial T,suffix):=by
  have length : (texHierarchyLabeledTableRowsMaterial T).length=q*(a*a):=by
    simp [texHierarchyLabeledTableRowsMaterial]
  have five : ∀ row∈texHierarchyLabeledTableRowsMaterial T,row.2.length=5:=by
    intro row member
    unfold texHierarchyLabeledTableRowsMaterial at member
    obtain ⟨i,eq⟩:=List.mem_ofFn.mp member
    rw [←eq]
    rfl
  rw [←length]
  exact texHierarchyLabeledRowsRoundTripMaterial _ five suffix

end TwoTapes.Physical.Preparation
