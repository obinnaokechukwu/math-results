module
public import SharpSparseBases.AlgorithmMachineGridAxisPrepare
public import SharpSparseBases.AlgorithmMachineGridNumericProducts
public import SharpSparseBases.AlgorithmMachineGridFinalProjectionClock
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridAxisPrepare
open Turing ConditionalTM2 SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
variable {d R N:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ}
theorem edge_row (i:Fin (d+2)) : edge i=true ↔ i=0 ∨ i=Fin.last (d+1):=by
  unfold edge
  rw [decide_eq_true_eq]
  constructor
  · rintro (h|h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by simp;omega))
  · rintro (h|h)
    · subst i;exact Or.inl rfl
    · subst i;exact Or.inr rfl
theorem chosen_out (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b):
    outAxes (sizes rz (R:=R) (N:=N)) (chosen rz g (R:=R) (N:=N))=chosen rz g (R:=R) (N:=N):=by
  funext i
  unfold outAxes
  cases he:edge i with
  | false=>rfl
  | true=>
    obtain h|h:=(edge_row i).mp he
    · subst i
      simp [sizes,CellAddressWriter.axisLengths,labels,chosen]
    · subst i
      simp [sizes,CellAddressWriter.axisLengths,labels,chosen]
theorem encoded_source (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b) (v:Reg):
    let hH:0<d+2:=by omega
    let ss:=sizes rz (R:=R) (N:=N)
    let axes:=chosen rz g (R:=R) (N:=N)
    Ticks (TM2.step machine) (priceFrom ss axes ⟨0,hH⟩)
      (cfg (some (.select ⟨0,hH⟩)) v ss (inWires axes) (fun _=>[]))
      (cfg none none ss (fun i=>UnaryRecordLookup.wire (axes i)) (fun i=>tokens (axes i).length)):=by
  intro hH ss axes
  have h:=encoded hH ss axes v
  change Ticks (TM2.step machine) (priceFrom ss axes ⟨0,hH⟩) (cfg (some (.select ⟨0,hH⟩)) v ss (inWires axes) (fun _=>[])) (cfg none none ss (fun i=>UnaryRecordLookup.wire (outAxes ss axes i)) (fun i=>tokens (outAxes ss axes i).length)) at h
  have he:outAxes ss axes=axes:=chosen_out (R:=R) (N:=N) rz g
  rw [he] at h
  exact h
theorem length_product (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b):
    GridNumericProducts.L (fun j:Fin (d+1)=>(chosen rz g (R:=R) (N:=N) j.succ).length)=(siteOrder b N).length:=by
  unfold GridNumericProducts.L
  have he:(fun j:Fin (d+1)=>(chosen rz g (R:=R) (N:=N) j.succ).length)=Fin.snoc b N:=by
    funext j
    refine Fin.lastCases ?_ (fun i=>?_) j
    · simp [chosen]
    · simp [chosen]
  rw [he,ofFn_snoc,List.prod_append]
  have hk:=congrArg List.length (keys_enum b)
  simp only [List.length_map,LocalDense.keys_length] at hk
  rw [←hk]
  simp [siteOrder,List.length_flatMap,List.prod_cons]
theorem last_count (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b):
    (chosen rz g (R:=R) (N:=N) (GridNumericProducts.Nidx (by omega : 0<d+1)).succ).length=N:=by
  have he:GridNumericProducts.Nidx (by omega : 0<d+1)=Fin.last d:=by apply Fin.ext;rfl
  rw [he]
  simp [chosen]
end SharpSparseBases.Algorithm.Binary.GridAxisPrepare
