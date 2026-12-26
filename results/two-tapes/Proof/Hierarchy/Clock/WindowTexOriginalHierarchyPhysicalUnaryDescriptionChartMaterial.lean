module
public import WindowTexOriginalHierarchyLabeledRowGrammarMaterial
public import WindowTexOriginalHierarchyPhysicalPayloadSkipWholeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texHierarchyUnaryFieldsEncodedLengthMaterial (fields : List Nat):
    (texHierarchyDescriptionFieldsEncodeMaterial fields).length=texHierarchyUnaryFieldsLengthMaterial fields :=by
  induction fields with
  | nil=>rfl
  | cons n ns ih=>
    simp only [texHierarchyDescriptionFieldsEncodeMaterial,List.length_append,List.length_replicate,
      List.length_cons,texHierarchyUnaryFieldsLengthMaterial,ih]
    omega

/-- When the physical description cells are the actual successive
encoded binary bits, their unary field charts follow at the
literal physical addresses. This provides the true delimiter
and field lengths for a measured row scan, not a supplied
runtime numerical seek. -/
theorem texHierarchyPhysicalUnaryDescriptionChartMaterial
    (fields : List Nat) (tape : Int→Option Bool) (start : Int)
    (loaded : ∀ i<(texHierarchyDescriptionFieldsEncodeMaterial fields).length,
      tape (start+Int.ofNat i)=(texHierarchyDescriptionFieldsEncodeMaterial fields)[i]?):
    TexHierarchyUnaryFieldsTapeChartMaterial tape start fields :=by
  induction fields generalizing start with
  | nil=>trivial
  | cons n ns ih=>
    let tail:=texHierarchyDescriptionFieldsEncodeMaterial ns
    have bits : texHierarchyDescriptionFieldsEncodeMaterial (n::ns)=List.replicate n true++false::tail:=rfl
    have total : (texHierarchyDescriptionFieldsEncodeMaterial (n::ns)).length=n+1+tail.length:=by
      rw [bits]
      simp only [List.length_append,List.length_replicate,List.length_cons]
      omega
    change (∀ i<n,tape (start+Int.ofNat i)=some true) ∧ tape (start+Int.ofNat n)=some false ∧
      TexHierarchyUnaryFieldsTapeChartMaterial tape (start+Int.ofNat n+1) ns
    refine ⟨?_,?_,?_⟩
    · intro i hi
      have inReplicate : i<(List.replicate n true).length:=by simpa only [List.length_replicate] using hi
      rw [loaded i (by rw [total];omega),bits,List.getElem?_append_left inReplicate]
      exact List.getElem?_replicate_of_lt hi
    · have atBoundary : (List.replicate n true).length≤n:=by simp
      rw [loaded n (by rw [total];omega),bits,List.getElem?_append_right atBoundary]
      simp
    · apply ih
      intro i hi
      have tailHi : i<tail.length:=hi
      have inside : n+1+i<(texHierarchyDescriptionFieldsEncodeMaterial (n::ns)).length:=by rw [total];omega
      have addr : start+Int.ofNat n+1+Int.ofNat i=start+Int.ofNat (n+1+i):=by
        simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
        omega
      have pastReplicate : (List.replicate n true).length≤n+1+i:=by
        rw [List.length_replicate]
        omega
      rw [addr,loaded (n+1+i) inside,bits,List.getElem?_append_right pastReplicate]
      have index : n+1+i-(List.replicate n true).length=i+1:=by
        rw [List.length_replicate]
        omega
      rw [index]
      rfl

end TwoTapes.Physical.Preparation
