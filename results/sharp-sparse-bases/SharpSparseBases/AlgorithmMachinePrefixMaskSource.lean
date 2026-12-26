module
public import SharpSparseBases.AlgorithmMachinePrefixMask
public import SharpSparseBases.AlgorithmWeightedOutcome

/-! Literal sample-prefix mask equals the finite image of the selected
column ranks (duplicates do not alter membership). -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PrefixMask
open Turing
open ConditionalTM2 (Ticks)

theorem mask_set {N:ℕ} (S:Finset (Fin N)) (j:Fin N):
    (Bitmap.mask S).set j.val true=Bitmap.mask (insert j S) := by
  apply List.ext_getElem
  · simp [Bitmap.mask]
  · intro i hi hj
    rw [List.getElem_set]
    by_cases he:i=j.val
    · simp [he,Bitmap.mask]
    · simp [he,Bitmap.mask,Finset.mem_insert,Fin.ext_iff,Ne.symm he]
theorem writeRanks_mask {N:ℕ} (xs:List (Fin N)) (S:Finset (Fin N)):
    writeRanks (Bitmap.mask S) (xs.map Fin.val)=Bitmap.mask (S∪xs.toFinset) := by
  induction xs generalizing S with
  | nil=>simp [writeRanks]
  | cons j xs ih=>
    simp only [List.map_cons,writeRanks,List.foldl_cons,mask_set]
    change writeRanks (Bitmap.mask (insert j S)) (xs.map Fin.val)=_
    rw [ih]
    congr 1
    ext x;simp [Finset.mem_union,Finset.mem_insert]
theorem encoded_source {N:ℕ} (xs:List (Fin N)):
    Ticks (TM2.step machine) ((((xs.map Fin.val).map (fun j=>4*j+6)).sum)+2)
      (input (xs.map Fin.val) N) (output (Bitmap.mask xs.toFinset)) := by
  have h:=encoded (xs.map Fin.val) N (by
    intro j hj;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hj;exact a.isLt)
  have he:List.replicate N false=Bitmap.mask (∅:Finset (Fin N)):=by
    apply List.ext_getElem
    · simp [Bitmap.mask]
    · intro i hi hj;simp [Bitmap.mask]
  rw [he,writeRanks_mask,Finset.empty_union] at h
  exact h
end SharpSparseBases.Algorithm.Binary.PrefixMask
