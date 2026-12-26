module
public import SharpSparseBases.AlgorithmMachineGridClassProvisionClock
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridClassProvisionLink
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker LocalOdometer
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
variable {d R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
set_option linter.unusedVariables false in
theorem encoded_class_source_one_tape (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b)
    (hR:0<R) (hN:0<N) (hC:0<C) (hb:∀i,0<b i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀m p,p∈incidence m↔p∈E m) (remaining:Finset (Fin C)) (target:ℕ) (w:ℕ) (hw:0<w) (hfit:C<2^w)
    (hr:∀j,0<ClassGridDenseAxes.rad R N z j) (T W:ℕ)
    (hR':R≤W) (hN':N≤W) (hC':C≤W) (hT:T≤W)
    (hs:∀j,sizes rz (R:=R) (N:=N) j≤W) (ha:∀j,(chosen rz g (R:=R) (N:=N) j).length≤W)
    (hi:(Recount.recountWire (rawRequests rz incidence)).length≤W) (hw':w≤W) (htarget:target≤W):
    let F:=dyadicClass (restrictRemaining E remaining) target
    let hH:0<d+2:=by omega
    let axes:=chosen rz g (R:=R) (N:=N)
    let ss:=sizes rz (R:=R) (N:=N)
    let es:=rawRequests rz incidence
    let P:=classPredicate rz F
    let cap:=(sourceSites R N b).length
    let raw:=(sourceSites R N b).map (fun p=>decide (actualCell g p∈F))
    let marks:=(sourceSites R N b).flatMap (fun p=>List.ofFn (fun m=>decide (actualCell g p∈E m)))
    let L:=(siteOrder b N).length
    let M:=L*C
    let rows:=GridProjectedLoop.sourceRows F g E T hb
    let G:=GridProjectedLoop.sourceGrid F g T
    let I:=DenseRowRead.dense (GridRowColumns G)
    let D:=DenseRowRead.dense (fun z:Fin (R*N)=>let p:Fin R×Fin N:=finProdFinEquiv.symm z; retainedRowMarks E G p.1 p.2)
    let D':=DenseRowRead.markedDense (GridRowColumns G) (retainedRowMarks E G)
    let rad:=GridGlobalTranspose.rad R N C
    let _gridIn:=GridSiteProjectionJoin.owners
        (GridSiteLoop.owners hH (initialState (GridSiteLoop.radices axes)) ss axes es P [] [] [] [])
        (GridProjectedLoop.owners (GridProjectedStage.owners N C T L M [] [] [] []) [] [])
    let gridOut:=GridSiteProjectionJoin.result
        (GridSiteLoop.owners hH (iterate (initialState (GridSiteLoop.radices axes)) cap) ss axes es P [] [] raw marks)
        (GridProjectedLoop.owners (GridProjectedStage.owners N C T L M [] [] [] []) I D)
    let prepPrice:=GridProvision.price ss (fun i=>(axes i).length) axes C T
    let r:=ClassGridDenseAxes.rad R N z
    let capC:=capacity (initialState r)
    let width:=(List.ofFn r).sum
    let residual:=Bitmap.mask remaining
    let static:=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights width) es residual
    let classIn:ClassDense.Cfg (d+2):=ClassDense.cfg (some (.gen (.mask (CellMask.firstPhase (d+2))))) none (initialState r) [false] [] static target
    let a:=GridProvisionJoin.owners (GridProvision.inputOwners ss axes C T (Recount.recountWire es) (LocalDense.table P (List.ofFn ss)))
    let initial:Cfg d:=⟨some (.classData (.gen (.mask (CellMask.firstPhase (d+2))))),none,owners classIn.stk a⟩
    let L0:=classInputP (d+2) W+GridFinalProjection.inputP (d+2) W
    let T0:=classP (d+2) W+GridProvision.provisionP d W+GridFinalProjection.clockP (d+2) W+3
    ∃ out:Cfg d,∃ z:TapeCfg Alphabet (Phase d) Reg,∃ t≤GridFinalProjection.tapeClock L0 T0,
      TrCfg out z ∧ Ticks (TM1.step (tr (machine d))) t (packedTape L0 initial) z ∧
      out.l=none ∧ out.var=none ∧
      project (GridProvisionJoin.gridLayout d) (project (provisionLayout d) out.stk)=GridFinalProjection.owners gridOut
          (GridGlobalTranspose.owners (iterate (initialState (GridGlobalTranspose.odRad rad)) (R*C*N)) rad D [] D' []) :=by
  intro F hH axes ss es P cap raw marks L M rows G I D D' rad gridIn gridOut prepPrice r capC width residual static classIn a initial L0 T0
  have hU:∀i,GridSiteLoop.radices axes i≤W:=fun i=>ha i.rev
  have hV:∀i,rad i≤W:=by intro i;fin_cases i <;> simp [rad,GridGlobalTranspose.rad,hR',hN',hC']
  have hClass:∀i,r i≤W:=by
    have he:r=(fun i=>ss i.rev):=class_rad_eq rz
    rw [he];exact fun i=>hs i.rev
  have hlr:∀x∈List.ofFn r,x≤W:=by intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact hClass i
  have hwidth:width≤(d+2)*W:=by simpa [width] using GridSiteClock.sum_bound (List.ofFn r) W hlr
  have hcap:capC≤W^(d+2):=by
    change capacity (initialState r)≤_
    rw [initial_capacity _ hr]
    simpa using GridSiteClock.prod_bound (List.ofFn r) W hlr
  have hreq:es.length≤W:=by simpa [es,rawRequests,Recount.sourceRequests] using hC'
  have hres:residual.length≤W:=by simpa [residual,Bitmap.mask_length] using hC'
  have hfit':∀i,∀x∈axes i,x≤W:=fun i x hx=>(chosen_fits rz g i x hx).le.trans (hs i)
  obtain ⟨n,hn,out,h,hl,hv,hp⟩:=encoded_class_source rz g hR hN hC hb E incidence hinc remaining target w hw hfit hr T W W hU hV hClass
  have hc:=class_clock_bound (d+2) W w width target capC es residual hw' hwidth htarget hcap hreq hi hres
  have hprep:=GridProvision.price_bound ss (fun i=>(axes i).length) axes C T W hs ha hfit' ha hC' hT
  have hclock:=GridFinalProjection.clock_bound rz g hR hN hC hb E incidence F T W hR' hN' hC' hT hs ha hi
  have hdata:(LocalDense.table P (List.ofFn ss)).length≤W^(d+2):=by
    have h:=GridSiteClock.prod_bound (List.ofFn ss) W (by intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact hs i)
    simpa [LocalDense.table,LocalDense.keys_length] using h
  have hclassInput:Bounded classIn.stk (classInputP (d+2) W):=
    bound_mono (ClassDense.dense_input_bound r W w width target hClass es residual) (class_input_bound (d+2) W w width target es residual hw' hwidth htarget hi hres)
  have hbound:Bounded initial.stk L0:=input_bound classIn.stk a _ _ hclassInput
    (GridProvisionJoin.input_bound ss axes C T W (Recount.recountWire es) (LocalDense.table P (List.ofFn ss)) hs ha hfit' hC' hT hi hdata)
  have hprice:n≤T0:=by
    change GridSiteLoop.runPrice hH ss axes (chosen_pos rz g hR hN hb) es P W 0 cap+raw.length+marks.length+3+
      GridProjectedLoop.loopPrice rows+I.length+D.length+4+GridGlobalTranspose.runPrice rad W 0 (R*C*N)+D'.length+3≤GridFinalProjection.clockP (d+2) W at hclock
    change _≤ClassDense.clock (d+2) W width capC w target es residual+GridProvision.price ss (fun i=>(axes i).length) axes C T+GridSiteLoop.runPrice hH ss axes (chosen_pos rz g hR hN hb) es P W 0 cap+raw.length+marks.length+3+
      GridProjectedLoop.loopPrice rows+I.length+D.length+4+GridGlobalTranspose.runPrice rad W 0 (R*C*N)+D'.length+6 at hn
    change n≤classP (d+2) W+GridProvision.provisionP d W+GridFinalProjection.clockP (d+2) W+3
    omega
  obtain ⟨z,t,ht,hz,htrace⟩:=ordinary_run initial out n L0 T0 h hprice hbound
  exact ⟨out,z,t,ht,hz,htrace,hl,hv,hp⟩
end SharpSparseBases.Algorithm.Binary.GridClassProvisionLink
