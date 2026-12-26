module
public import SharpSparseBases.AlgorithmMachineGridGlobalTransposeSource
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridGlobalTranspose
open SharpSparseBases.Algorithm WeightedGreedy GridProjectionMeaning GridChosenSource
variable {d R N C:ℕ} {Z:Fin d→Type} {b:Fin d→ℕ} [∀i,DecidableEq (Z i)]
def markMatrix {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g):Fin R→Fin N→Fin C→Bool:=
  fun x y c=>decide (y∈GridMarkedColumns E G x c)
theorem raw_table {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g):
    rawWord (markMatrix E G)=DenseRowRead.dense (fun z:Fin (R*N)=>let p:Fin R×Fin N:=finProdFinEquiv.symm z; retainedRowMarks E G p.1 p.2):=by
  rw [←global_mark_table E G]
  unfold rawWord
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext x
  rw [product_flatten]
  rfl
theorem out_table {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g):
    outWord (markMatrix E G)=DenseRowRead.markedDense (GridRowColumns G) (retainedRowMarks E G):=by
  unfold outWord rawWord DenseRowRead.markedDense DenseRowRead.marked DenseRowRead.dense DenseRowRead.rowBits
  rw [←product_flatten (fun (x:Fin R) (c:Fin C)=>List.ofFn (fun y:Fin N=>decide (y∈markColumns (GridRowColumns G x) (retainedRowMarks E G x) c)))]
  rw [List.flatten_flatten,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext x
  simp only [Function.comp_apply]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext c
  rw [retainedRowMarks_columns]
  rfl
end SharpSparseBases.Algorithm.Binary.GridGlobalTranspose
