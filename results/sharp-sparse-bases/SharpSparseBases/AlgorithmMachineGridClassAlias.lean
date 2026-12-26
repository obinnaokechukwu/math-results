module
public import SharpSparseBases.AlgorithmMachineClassGridDenseAxes
public import SharpSparseBases.AlgorithmMachineGridChosenLabels
public import SharpSparseBases.AlgorithmMachineGridSiteSourceLoop
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridChosenSource
open SharpSparseBases.Algorithm WeightedGreedy
variable {d R N C:ℕ} {Z:Fin d→Type} {z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem class_size (rz:∀i,Z i≃Fin (z i)) (j:Fin (d+2)):
    sizes rz (R:=R) (N:=N) j=ClassGridDenseAxes.axisSize R N z (ClassGridDenseAxes.axisOrder d j):=by
  refine Fin.cases ?_ (fun k=>?_) j
  · simp [sizes,CellAddressWriter.axisLengths,labels,ClassGridDenseAxes.axisSize]
  · refine Fin.lastCases ?_ (fun i=>?_) k
    · simp [sizes,CellAddressWriter.axisLengths,labels,ClassGridDenseAxes.axisSize]
    · simp [sizes,CellAddressWriter.axisLengths,labels,ClassGridDenseAxes.axisSize]
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem class_rad_eq (rz:∀i,Z i≃Fin (z i)):
    ClassGridDenseAxes.rad R N z=fun j=>sizes rz (R:=R) (N:=N) j.rev:=by
  funext j
  exact (class_size rz j.rev).symm
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem class_block_order (rz:∀i,Z i≃Fin (z i)):
    ClassDense.blockOrder (ClassGridDenseAxes.rad R N z) (ClassGridDenseAxes.labels rz)=
      (List.ofFn (labels rz (R:=R) (N:=N))).flatten:=by
  unfold ClassDense.blockOrder ClassGridDenseAxes.labels
  change (List.ofFn (fun j:Fin (d+2)=>List.ofFn (ClassGridDenseAxes.label rz (ClassGridDenseAxes.axisOrder d j.rev)))).reverse.flatten=_
  rw [ClassGridDenseAxes.ofFn_rev (fun j:Fin (d+2)=>List.ofFn (ClassGridDenseAxes.label rz (ClassGridDenseAxes.axisOrder d j))),List.reverse_reverse]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  refine Fin.cases ?_ (fun k=>?_) j
  · rfl
  · refine Fin.lastCases ?_ (fun i=>?_) k
    · rw [ClassGridDenseAxes.order_last];change List.ofFn (fun y:Fin N=>(Sum.inr (Sum.inr y):Recount.Label R N Z))=_;simp [labels]
    · rw [ClassGridDenseAxes.order_mid];change List.ofFn (fun j:Fin (z i)=>(Sum.inr (Sum.inl ⟨i,(rz i).symm j⟩):Recount.Label R N Z))=_;simp [labels]
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem class_dims (rz:∀i,Z i≃Fin (z i)):
    List.ofFn (sizes rz (R:=R) (N:=N))=LocalGridMembership.dims d R N z:=by
  rw [←ClassGridDenseAxes.rad_list, class_rad_eq rz,ClassGridDenseAxes.ofFn_rev,List.reverse_reverse]
theorem class_dense_word (rz:∀i,Z i≃Fin (z i)) (hr:∀i,0<ClassGridDenseAxes.rad R N z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c a,a∈incidence c↔a∈E c) (remaining:Finset (Fin C)) (target:ℕ):
    ClassDense.denseTable (ClassGridDenseAxes.rad R N z) (Bitmap.mask remaining) (rawRequests rz incidence) target=
    LocalDense.table (classPredicate rz (dyadicClass (restrictRemaining E remaining) target)) (List.ofFn (sizes rz (R:=R) (N:=N))):=by
  have h:=ClassGridDenseAxes.dense_table_exact rz hr E incidence hinc remaining target
  rw [class_block_order rz] at h
  rw [class_dims rz]
  exact h
end SharpSparseBases.Algorithm.Binary.GridChosenSource
