module
public import SharpSparseBases.AlgorithmMachineGridSiteSourceLoop
public import SharpSparseBases.AlgorithmMachineGridProjectedSource
public import SharpSparseBases.AlgorithmMachineDenseRowSource
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridChosenSource
open SharpSparseBases.Algorithm WeightedGreedy GridProjectedRow GridProjectionMeaning
variable {d R N C:ℕ} {Z:Fin d→Type} {b:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)]
omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in

theorem source_hits_rows (g:GridDraw Z b) (F:Finset (GridCell (Fin R) (Fin N) Z)):
    (sourceSites R N b).map (fun p=>decide (actualCell g p∈F))=
     (List.ofFn (fun x:Fin R=>(GridRowTrimJoin.rawRows F g x).flatten)).flatten := by
  unfold sourceSites GridRowTrimJoin.rawRows siteOrder actualCell
  simp [List.map_ofFn,List.flatMap_def,List.map_map,Function.comp_def]

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem source_marks_rows (g:GridDraw Z b) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)):
    (sourceSites R N b).flatMap (fun p=>List.ofFn (fun m=>decide (actualCell g p∈E m)))=
     (List.ofFn (fun x:Fin R=>rawOriginalMarks E g x)).flatten := by
  unfold sourceSites rawOriginalMarks actualCell
  rw [List.flatMap_assoc]
  simp [List.flatMap_def,List.map_ofFn,Function.comp_def]

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem global_i_table {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
    (G:RetainedGrid F g):
    (List.ofFn (fun x:Fin R=>List.ofFn (fun y:Fin N=>decide (y∈GridRowColumns G x)))).flatten=
      DenseRowRead.dense (GridRowColumns G) := by
  rfl

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem global_mark_table {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g):
    (List.ofFn (fun x:Fin R=>List.ofFn (fun z:Fin (N*C)=>let v:Fin N×Fin C:=finProdFinEquiv.symm z;decide (v.1∈GridMarkedColumns E G x v.2)))).flatten=
      DenseRowRead.dense (fun z:Fin (R*N)=>let p:Fin R×Fin N:=finProdFinEquiv.symm z; retainedRowMarks E G p.1 p.2) := by
  unfold DenseRowRead.dense DenseRowRead.rowBits
  rw [←product_flatten (fun (x:Fin R) (y:Fin N)=>List.ofFn (fun c:Fin C=>decide (c∈retainedRowMarks E G x y)))]
  rw [List.flatten_flatten]
  apply congrArg List.flatten
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext x
  simp only [Function.comp_apply]
  rw [product_flatten]
  apply congrArg List.ofFn
  funext z
  simp [retainedRowMarks]
end SharpSparseBases.Algorithm.Binary.GridChosenSource
