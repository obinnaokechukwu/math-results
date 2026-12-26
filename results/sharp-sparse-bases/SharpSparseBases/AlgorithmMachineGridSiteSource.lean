module
public import SharpSparseBases.AlgorithmMachineGridSiteEval

/-! Actual raw chosen grid site query: the physical input comprises
axis list rank records and current index owners, original E incidence
records, and literal F dense table. The actual output contains the
class F membership bit and all original marks of the corresponding
source cell, with no supplied selected rank, site address, or mask. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSiteEval
open Turing ConditionalTM2 StackLinker SharpSparseBases.Algorithm WeightedGreedy CellAddressWriter
variable {H d R N C : ℕ} {Z : Fin d→Type} [∀ i,DecidableEq (Z i)] [∀ i,Fintype (Z i)]
theorem encoded_source (hH:0<H) (axes:Fin H→List (Recount.Label R N Z)) (chosen:Fin H→List ℕ) (idx:Fin H→ℕ)
    (hi:∀ i,idx i<(chosen i).length) (hv:∀ i,GridRankSelection.selected idx chosen hi i<(axes i).length)
    (hd:(List.ofFn axes).flatten.Nodup) (ho:∀ q,q∈(List.ofFn axes).flatten)
    (c:GridCell (Fin R) (Fin N) Z)
    (hc:List.ofFn (selected axes (GridRankSelection.selected idx chosen hi) hv)=Recount.labels c)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀ m z,z∈incidence m↔z∈E m)
    (P:List ℕ→Bool) (F:Finset (GridCell (Fin R) (Fin N) Z)) (hP:P (List.ofFn (GridRankSelection.selected idx chosen hi))=decide (c∈F))
    (hvalid:LocalDense.Valid (List.ofFn (axisLengths axes)) (List.ofFn (GridRankSelection.selected idx chosen hi))):
    let order:=(List.ofFn axes).flatten
    let rs:=Recount.sourceRequests order incidence
    let out:=output hH idx (axisLengths axes) chosen hi rs P
    Ticks (TM2.step (machine hH)) (price hH idx (axisLengths axes) chosen hi rs) (input hH idx (axisLengths axes) chosen rs P) out ∧
      out.stk (.marks (.read (.read .marks)))=List.ofFn (fun m=>decide (c∈E m)) ∧ out.stk (.hit .out)=[decide (c∈F)] := by
  intro order rs out
  let ranks:=GridRankSelection.selected idx chosen hi
  have hm:=CellAddressRecount.encoded_source hH axes ranks hv hd ho c hc E incidence hinc
  have ha:CellAddressRecount.cell hH (axisLengths axes) ranks=Recount.sourceCell order c:=by
    rw [initial_address_indices hH axes ranks hv hd,hc]
    simp only [Recount.sourceCell,order]
    apply List.map_congr_left
    intro q hq
    congr 1
    exact CellAddressRecount.beq_unique _ _ (by infer_instance) (by infer_instance)
  have hw:CellAddressRecount.width hH (axisLengths axes)=order.length:=initial_width hH axes
  obtain ⟨out',h,he,_,hv',hbit,_⟩:=encoded hH idx (axisLengths axes) chosen hi rs P
    (by rw [ha,hw];exact CellMaskRecount.source_cell_valid order ho c)
    (by rw [hw];intro q hq a ham i hI;exact (by simpa [Recount.sourceRow] using Recount.sourceRequest_valid order ho (CellMaskRecount.singleBox c) incidence q hq a ham i hI)) hvalid
  change out'=out at he
  rw [he] at h hv' hbit
  refine ⟨h,?_,by simpa [hP] using hbit⟩
  have hmark:=congrFun hv' (CellAddressRecount.Bank.read (.read .marks))
  change (out.stk (.marks (.read (.read .marks)))).map id=_ at hmark
  rw [List.map_id] at hmark
  exact hmark.trans hm.2
end SharpSparseBases.Algorithm.Binary.GridSiteEval
