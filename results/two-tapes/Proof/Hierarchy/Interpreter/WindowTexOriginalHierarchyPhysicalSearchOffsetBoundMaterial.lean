module
public import WindowTexOriginalHierarchyPhysicalLabeledSearchMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual selected payload's right boundary lies within
the complete physically loaded row-field description. The
exact offset already used by the measured search is bounded
using the same genuine lookup, not a fabricated address. -/
theorem texHierarchyPhysicalSearchOffsetBoundMaterial (key : TexHierarchyLabeledKeyMaterial)
    (rows : List TexHierarchyLabeledRowMaterial) (payload : List Nat)
    (lookup : texHierarchyLabeledLookupMaterial key rows=some payload) :
    texHierarchyPhysicalLabeledSearchOffsetMaterial key rows+texHierarchyUnaryFieldsLengthMaterial payload≤
      texHierarchyUnaryFieldsLengthMaterial (texHierarchyLabeledRowsFieldsMaterial rows) :=by
  induction rows with
  | nil=>simp [texHierarchyLabeledLookupMaterial] at lookup
  | cons row tail ih=>
    change texHierarchyUnaryFieldsLengthMaterial (texHierarchyLabeledRowFieldsMaterial row++texHierarchyLabeledRowsFieldsMaterial tail)
      ≥texHierarchyPhysicalLabeledSearchOffsetMaterial key (row::tail)+texHierarchyUnaryFieldsLengthMaterial payload
    rw [texHierarchyUnaryFieldsLengthAppendMaterial]
    by_cases found : row.1=key
    · rw [texHierarchyLabeledLookupMaterial,ite_eq_left found] at lookup
      have same : row.2=payload:=Option.some.inj lookup
      rw [texHierarchyPhysicalLabeledSearchOffsetMaterial,ite_eq_left found,←same]
      change texHierarchyUnaryFieldsLengthMaterial [row.1.1,row.1.2.1,row.1.2.2]+texHierarchyUnaryFieldsLengthMaterial row.2≤
        texHierarchyUnaryFieldsLengthMaterial ([row.1.1,row.1.2.1,row.1.2.2]++row.2)+_
      rw [texHierarchyUnaryFieldsLengthAppendMaterial]
      omega
    · rw [texHierarchyLabeledLookupMaterial,ite_eq_right found] at lookup
      rw [texHierarchyPhysicalLabeledSearchOffsetMaterial,ite_eq_right found]
      have prior:=ih lookup
      omega

end TwoTapes.Physical.Preparation
