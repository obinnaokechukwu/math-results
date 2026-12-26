module
public import SharpSparseBases.AlgorithmMachineGridPreparedRearm
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRawClassPrepare
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker LocalOdometer
open CountedTapeShuttle (TapeCfg)
open GridRawClassProvisionLink (rawClassPrepP)
open GridClassProvisionLink (classP)
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
variable {d R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
set_option linter.unusedVariables false in
theorem encoded_prepared_source_one_tape (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b)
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
    let classIn:=ClassRawQuery.input r w target es residual
    let a:=GridProvisionJoin.owners (GridProvision.inputOwners ss axes C T (Recount.recountWire es) (LocalDense.table P (List.ofFn ss)))
    let initial:GridRawClassProvisionLink.Cfg d:=⟨some (.classData (.prep (.copy (.read true)))),none,GridRawClassProvisionLink.owners classIn.stk a⟩
    let L0:=5*W+GridFinalProjection.inputP (d+2) W
    let T0:=rawClassPrepP (d+2) W+classP (d+2) W+GridProvision.provisionP d W+GridFinalProjection.clockP (d+2) W+3
    let s:=inputs initial.stk C T
    let ct:=counts ss C T
    let ready:Cfg d:=⟨some (beginAt d 0),none,s⟩
    let L1:=L0+W
    let T1:=T0+(d+4)*(3*W+4)+1
    ∃ out:Cfg d,∃ tape:TapeCfg Alphabet (Phase d) Reg,∃ t≤GridFinalProjection.tapeClock L1 T1,TrCfg out tape ∧ Ticks (TM1.step (tr (machine d))) t (packedTape L1 ready) tape ∧
      out.l=none ∧ out.var=none ∧
      project (GridProvisionJoin.gridLayout d) (project (GridRawClassProvisionLink.provisionLayout d) (project (coreLayout d) out.stk))=GridFinalProjection.owners gridOut
          (GridGlobalTranspose.owners (iterate (initialState (GridGlobalTranspose.odRad rad)) (R*C*N)) rad D [] D' []) ∧
      (∀i,out.stk (.core (.classData (.axis i)))=List.replicate (r i) true) ∧
      (∀i,out.stk (.core (.classData (.radix i)))=List.replicate (r i-1) false) ∧
      out.stk (.core (.classData .unit))=bits w 1 ∧
      out.stk (.core (.classData .target))=LevelMatch.tok target ∧
      out.stk (.core (.classData (.static .residual)))=residual ∧
      out.stk (.core (.classData (.static .zeroNum)))=bits w 0 ∧
      out.stk (.core (.classData (.static .zeroCount)))=bits w 0 ∧
      out.stk (.core (.classData (.static .incidence)))=Recount.recountWire es ∧
      out.stk .targets=List.replicate C true ∧ out.stk .quota=List.replicate T true :=by
  intro F hH axes ss es P cap raw marks L M rows G I D D' rad gridIn gridOut prepPrice r capC width residual static classIn a initial L0 T0 s ct ready L1 T1
  obtain ⟨out,n,hn,h,hB,hl,hv,hp,hA,hRad,hU,hTar,hRes,hNum,hCount,hInc,hCout,hTout⟩:=
    encoded_prepared_source rz g hR hN hC hb E incidence hinc remaining target w hw hfit hr T W hR' hN' hC' hT hs ha hi hw' htarget
  obtain ⟨tape,t,ht,hrel,htrace⟩:=ordinary_run ready out n L1 T1 h hn hB
  exact ⟨out,tape,t,ht,hrel,htrace,hl,hv,hp,hA,hRad,hU,hTar,hRes,hNum,hCount,hInc,hCout,hTout⟩
end SharpSparseBases.Algorithm.Binary.GridRawClassPrepare
