module
public import SharpSparseBases.AlgorithmMachineGridChosenProvision
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridChosenProvision
open Turing ConditionalTM2 StackLinker LocalOdometer SharpSparseBases.Algorithm WeightedGreedy GridChosenSource GridJobs GridSlotsLoop GridPrep GridSupportLookup GridProvisionJoin GridDynamicOwners GridCandidateMaster
variable {d a R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_chosen_projection (Lims:Limits b z R N a) (rz:∀i,Z i≃Fin (z i)) (seed:GridDraw Z b)
    (hR:0<R) (hN:0<N) (hC:0<C) (hb:∀i,0<b i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀m p,p∈incidence m↔p∈E m) (F:Finset (GridCell (Fin R) (Fin N) Z)) (T U V:ℕ)
    (hU:∀i,LocalGridLookup.rad d R N b i≤U)
    (hV:∀i,GridGlobalTranspose.rad R N C i≤V):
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
    ∃ n≤GridPrep.price d a Lims.U Lims.w+1+prepPrice+GridSiteLoop.runPrice hH ss axes (chosen_pos rz g hR hN hb) es P U 0 cap+raw.length+marks.length+3+
      GridProjectedLoop.loopPrice rows+I.length+D.length+4+
      GridGlobalTranspose.runPrice rad V 0 (R*C*N)+D'.length+4,
      ∃ out, Ticks (TM2.step (GridChosenProvision.machine d a Lims.ha)) n
        ⟨some (.choose (GridPrep.startPhase d a)),none,GridChosenProvision.owners (GridPrep.cfg none none (GridPrep.rawFrame b z R N Lims.w Lims.B Lims.RT (LocalDense.table P (List.ofFn ss)))).stk C T (Recount.recountWire es)⟩ ⟨none,none,out⟩ ∧
        project (GridProvisionJoin.gridLayout d) (project (layout d a) out)=GridFinalProjection.owners gridOut
          (GridGlobalTranspose.owners (iterate (initialState (GridGlobalTranspose.odRad rad)) (R*C*N)) rad D [] D' [])  :=by
  intro S s g hH axes ss es P cap raw marks L M rows G I D D' rad gridIn gridOut prepPrice
  have hu:∀i,GridSiteLoop.radices axes i≤U:=by
    intro i
    change (axes i.rev).length≤U
    rw [show (axes i.rev).length=LocalGridLookup.rad d R N b i.rev from congrFun (chosen_length rz g) i.rev]
    exact hU i.rev
  obtain ⟨nc,hc,hchoose⟩:=GridPrep.encoded_grid_raw Lims F rz seed hb
  obtain ⟨np,hp,out,hproj,hl,hr,hview⟩:=GridProvisionJoin.encoded_source_provisioned rz g hR hN hC hb E incidence hinc F T U V hu hV
  have hdata:List.ofFn ss=List.ofFn (LocalGridLookup.rad d R N z):=congrArg List.ofFn (size_rad rz)
  rw [←hdata] at hchoose
  have hv:=decoded_ready (C:=C) Lims F rz (outerState Lims F rz s d) g T (Recount.recountWire es)
  obtain ⟨result,ht,hget,_⟩:=choose_then_project Lims.ha _ _ _ C T (Recount.recountWire es) nc np hchoose _ hv out hproj hl hr
  refine ⟨nc+np+1,?_,result,ht,?_⟩
  · dsimp only [prepPrice,ss,axes,es,P,cap,raw,marks,rows,G,I,D,D',rad,L,M];dsimp only at hp;omega
  · 
    rw [hget]
    exact hview
end SharpSparseBases.Algorithm.Binary.GridChosenProvision
