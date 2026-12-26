module
public import SharpSparseBases.AlgorithmMachineGridProjectionClock
public import SharpSparseBases.AlgorithmMachineGridSiteClock
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridFinalProjection
open Turing ConditionalTM2 CountedStackCompiler LocalOdometer
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
variable {d R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
def major (H W:ℕ):ℕ:=(W+1)^H
def clockP (H W:ℕ):ℕ:=
  major H W*GridSiteClock.stepP H W+major H W+major H W*W+3+
  W*(GridProjectedLoop.stageP (major H W)+1)+1+W^2+W^3+4+
  W^3*GridGlobalTranspose.stepP W+W^3+3
theorem source_count (R N:ℕ) (b:Fin d→ℕ):
    (sourceSites R N b).length=R*((enumIndex b).length*N):=by
  simp [sourceSites,siteOrder,List.length_flatMap,List.map_ofFn,Function.comp_def,List.ofFn_const,List.sum_replicate]
theorem dense_length {R N:ℕ} (I:Fin R→Finset (Fin N)):(DenseRowRead.dense I).length=R*N:=by
  simp [DenseRowRead.dense,DenseRowRead.rowBits,List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const,List.sum_replicate]
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem cap_bound (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b)
    (hR:0<R) (hN:0<N) (hb:∀i,0<b i) (W:ℕ)
    (ha:∀j,(chosen rz g (R:=R) (N:=N) j).length≤W):
    (sourceSites R N b).length≤W^(d+2):=by
  have hpos:=chosen_pos rz g hR hN hb
  rw [←sourceCap rz g hpos,initial_capacity (GridSiteLoop.radices (chosen rz g (R:=R) (N:=N))) (fun i=>hpos i.rev)]
  have hh:=GridSiteClock.prod_bound (List.ofFn (GridSiteLoop.radices (chosen rz g (R:=R) (N:=N)))) W
    (by intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact ha i.rev)
  simpa using hh
omit [∀i,Fintype (Z i)] in
theorem clock_bound (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b)
    (hR:0<R) (hN:0<N) (hC:0<C) (hb:∀i,0<b i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (T W:ℕ)
    (hR':R≤W) (hN':N≤W) (hC':C≤W) (hT:T≤W)
    (hs:∀j,sizes rz (R:=R) (N:=N) j≤W) (ha:∀j,(chosen rz g (R:=R) (N:=N) j).length≤W)
    (hw:(Recount.recountWire (rawRequests rz incidence)).length≤W):
    let hH:0<d+2:=by omega
    let axes:=chosen rz g (R:=R) (N:=N)
    let ss:=sizes rz (R:=R) (N:=N)
    let es:=rawRequests rz incidence
    let P:=classPredicate rz F
    let cap:=(sourceSites R N b).length
    let raw:=(sourceSites R N b).map (fun p=>decide (actualCell g p∈F))
    let marks:=(sourceSites R N b).flatMap (fun p=>List.ofFn (fun m=>decide (actualCell g p∈E m)))
    let rows:=GridProjectedLoop.sourceRows F g E T hb
    let G:=GridProjectedLoop.sourceGrid F g T
    let I:=DenseRowRead.dense (GridRowColumns G)
    let D:=DenseRowRead.dense (fun z:Fin (R*N)=>let p:Fin R×Fin N:=finProdFinEquiv.symm z; retainedRowMarks E G p.1 p.2)
    let D':=DenseRowRead.markedDense (GridRowColumns G) (retainedRowMarks E G)
    let rad:=GridGlobalTranspose.rad R N C
    GridSiteLoop.runPrice hH ss axes (chosen_pos rz g hR hN hb) es P W 0 cap+raw.length+marks.length+3+
      GridProjectedLoop.loopPrice rows+I.length+D.length+4+
      GridGlobalTranspose.runPrice rad W 0 (R*C*N)+D'.length+3≤clockP (d+2) W :=by
  intro hH axes ss es P cap raw marks rows G I D D' rad
  have hcap0:=cap_bound rz g hR hN hb W ha
  have hcap:cap≤major (d+2) W:=hcap0.trans (Nat.pow_le_pow_left (by omega) _)
  have hW:W≤major (d+2) W:=by
    unfold major
    calc W≤W+1:=by omega
         _=(W+1)^1:=by simp
         _≤_:=Nat.pow_le_pow_right (by omega) (by omega)
  have hEC:es.length≤W:=by
    change (Recount.sourceRequests _ incidence).length≤W
    simpa [Recount.sourceRequests] using hC'
  have hfit:∀j,∀x∈axes j,x<ss j:=chosen_fits rz g
  have hsite:=GridSiteClock.run_price_bound hH ss axes (chosen_pos rz g hR hN hb) es P W 0 cap hs ha hfit hw hEC
  have hsite':GridSiteLoop.runPrice hH ss axes (chosen_pos rz g hR hN hb) es P W 0 cap≤major (d+2) W*GridSiteClock.stepP (d+2) W:=
    hsite.trans (Nat.mul_le_mul_right _ hcap)
  have hraw:raw.length=cap:=by simp [raw,cap]
  have hmarks:marks.length=cap*C:=by simp [marks,cap,List.length_flatMap]
  have hM:marks.length≤major (d+2) W*W:=by rw [hmarks];exact Nat.mul_le_mul hcap hC'
  have he:cap=R*((enumIndex b).length*N):=source_count R N b
  have henum:(enumIndex b).length≤major (d+2) W:=by
    have h0:(enumIndex b).length≤(enumIndex b).length*N:=by
      simpa using Nat.mul_le_mul_left (enumIndex b).length (show 1≤N by omega)
    have h1:(enumIndex b).length*N≤R*((enumIndex b).length*N):=by
      simpa using Nat.mul_le_mul_right ((enumIndex b).length*N) (show 1≤R by omega)
    exact h0.trans (h1.trans (he ▸ hcap))
  have hrows:∀r∈rows,r.raw.length≤major (d+2) W ∧ r.blocks.length≤major (d+2) W:=by
    intro r hr
    obtain ⟨x,rfl⟩:=List.mem_ofFn.mp hr
    simpa [GridProjectedLoop.sourceRow,GridRowTrimJoin.rawRows,GridProjectedRow.sourceBlocks] using henum
  have hrow:=GridProjectedLoop.loop_price_bound rows (major (d+2) W) (hN'.trans hW) (hC'.trans hW) (hT.trans hW) hrows
  have hrowslen:rows.length=R:=by simp [rows,GridProjectedLoop.sourceRows]
  rw [hrowslen] at hrow
  have hrow':GridProjectedLoop.loopPrice rows≤W*(GridProjectedLoop.stageP (major (d+2) W)+1)+1:=
    hrow.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hR') _)
  have hI:I.length≤W^2:=by unfold I;rw [dense_length,pow_two];exact Nat.mul_le_mul hR' hN'
  have hD:D.length≤W^3:=by unfold D;rw [dense_length,pow_succ,pow_two];exact Nat.mul_le_mul (Nat.mul_le_mul hR' hN') hC'
  have hD':D'.length≤W^3:=by unfold D' DenseRowRead.markedDense;rw [dense_length,pow_succ,pow_two];exact Nat.mul_le_mul (Nat.mul_le_mul hR' hC') hN'
  have hV:∀i,rad i≤W:=by intro i;fin_cases i <;> simp [rad,GridGlobalTranspose.rad,hR',hN',hC']
  have htrans:=GridGlobalTranspose.run_price_bound rad (GridGlobalTranspose.rad_pos hR hN hC) W 0 (R*C*N) hV
  have hRCN:R*C*N≤W^3:=by rw [pow_succ,pow_two];exact Nat.mul_le_mul (Nat.mul_le_mul hR' hC') hN'
  have ht':GridGlobalTranspose.runPrice rad W 0 (R*C*N)≤W^3*GridGlobalTranspose.stepP W:=htrans.trans (Nat.mul_le_mul_right _ hRCN)
  unfold clockP
  omega
end SharpSparseBases.Algorithm.Binary.GridFinalProjection
