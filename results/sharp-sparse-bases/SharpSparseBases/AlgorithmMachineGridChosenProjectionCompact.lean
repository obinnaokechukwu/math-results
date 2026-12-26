module
public import SharpSparseBases.AlgorithmMachineGridChosenProjectionOwners
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridChosenProvision
open Turing ConditionalTM2 StackLinker LocalOdometer SharpSparseBases.Algorithm WeightedGreedy GridChosenSource GridJobs GridSlotsLoop GridPrep GridSupportLookup GridProvisionJoin GridDynamicOwners GridCandidateMaster
variable {d a R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_chosen_projection_compact (Lims:Limits b z R N a) (rz:∀i,Z i≃Fin (z i)) (seed:GridDraw Z b)
    (hR:0<R) (hN:0<N) (hC:0<C) (hb:∀i,0<b i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀m p,p∈incidence m↔p∈E m) (F:Finset (GridCell (Fin R) (Fin N) Z)) (T W:ℕ)
    (hR':R≤W) (hN':N≤W) (hC':C≤W) (hT:T≤W)
    (hs:∀i,sizes rz (R:=R) (N:=N) i≤W)
    (hU:∀i,LocalGridLookup.rad d R N b i≤W)
    (hw:(Recount.recountWire (rawRequests rz incidence)).length≤W):
    let S:GridSupports Z b:=fullGridSupport
    let s:Packed Z b:=⟨S,fullGridSeed seed⟩
    let g:=gridChoose (fun k:GridSlot b=>List.ofFn (rz k.1).symm) (slotsOrder b) F S s.2 a Lims.B Lims.RT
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
    let _rows:=GridProjectedLoop.sourceRows F g E T hb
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
    let _prepPrice:=GridProvision.price ss (fun i=>(axes i).length) axes C T
    ∃ n≤GridPrep.price d a Lims.U Lims.w+GridProvision.provisionP d W+GridFinalProjection.clockP (d+2) W+2,
      ∃ out, Ticks (TM2.step (GridChosenProvision.machine d a Lims.ha)) n
        ⟨some (.choose (GridPrep.startPhase d a)),none,GridChosenProvision.owners (GridPrep.cfg none none (GridPrep.rawFrame b z R N Lims.w Lims.B Lims.RT (LocalDense.table P (List.ofFn ss)))).stk C T (Recount.recountWire es)⟩ ⟨none,none,out⟩ ∧
        project (GridProvisionJoin.gridLayout d) (project (layout d a) out)=GridFinalProjection.owners gridOut
          (GridGlobalTranspose.owners (iterate (initialState (GridGlobalTranspose.odRad rad)) (R*C*N)) rad D [] D' [])  :=by
  intro S s g hH axes ss es P cap raw marks L M rows G I D D' rad gridIn gridOut prepPrice
  have hV:∀i,GridGlobalTranspose.rad R N C i≤W:=by intro i;fin_cases i <;> simp [GridGlobalTranspose.rad,hR',hN',hC']
  obtain ⟨n,hn,out,ht,hout⟩:=encoded_chosen_projection Lims rz seed hR hN hC hb E incidence hinc F T W W hU hV
  have hal:∀i,(axes i).length≤W:=fun i=>by rw [show (axes i).length=LocalGridLookup.rad d R N b i from congrFun (chosen_length rz g) i];exact hU i
  have hfit:∀i,∀x∈axes i,x≤W:=fun i x hx=>(chosen_fits rz g i x hx).le.trans (hs i)
  have hprep:=GridProvision.price_bound ss (fun i=>(axes i).length) axes C T W hs hal hfit hal hC' hT
  have hclock:=GridFinalProjection.clock_bound rz g hR hN hC hb E incidence F T W hR' hN' hC' hT hs hal hw
  have hprice:n≤GridPrep.price d a Lims.U Lims.w+GridProvision.provisionP d W+GridFinalProjection.clockP (d+2) W+2:=by
    dsimp only [ss,axes,g,s,S] at hprep
    dsimp only [g,s,S] at hclock hn
    omega
  exact ⟨n,hprice,out,ht,hout⟩
end SharpSparseBases.Algorithm.Binary.GridChosenProvision
