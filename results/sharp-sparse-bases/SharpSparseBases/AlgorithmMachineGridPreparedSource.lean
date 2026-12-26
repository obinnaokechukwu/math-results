module
public import SharpSparseBases.AlgorithmMachineGridRawClassSourceFrame
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRawClassPrepare
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker LocalOdometer
open CountedTapeShuttle (TapeCfg)
open GridRawClassProvisionLink (rawClassPrepP)
open GridClassProvisionLink (classP)
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
variable {d R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
set_option linter.unusedVariables false in
theorem encoded_prepared_source (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b)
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
    ∃ out:Cfg d,∃ t≤T1,Ticks (TM2.step (machine d)) t ready out ∧ Bounded ready.stk L1 ∧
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
  obtain ⟨b,n,hn,ht,hbound,hl,hv,hp,hA,hRad,hU,hTar,hRes,hNum,hCount,hInc⟩:=
    GridRawClassProvisionLink.encoded_raw_class_source_frame rz g hR hN hC hb E incidence hinc remaining target w hw hfit hr T W hR' hN' hC' hT hs ha hi hw' htarget
  have hclass:∀i,initial.stk (GridRawClassProvisionLink.classRawAxis i)=List.replicate (ss i) true:=by
    intro i
    change List.replicate (r i.rev) true=List.replicate (ss i) true
    have he:r=(fun j=>ss j.rev):=class_rad_eq rz
    rw [he];simp
  have hsizes:∀i,initial.stk (GridRawClassProvisionLink.sizeOwner i)=List.replicate (ss i) false:=fun _=>rfl
  have hC:initial.stk (GridRawClassProvisionLink.targetCountOwner d)=List.replicate C false:=rfl
  have hT':initial.stk (GridRawClassProvisionLink.quotaOwner d)=List.replicate T false:=rfl
  obtain ⟨out,h,hl',hv',hp',hCout,hTout⟩:=joined initial b n rfl rfl hl hv ht ss C T hclass hsizes hC hT'
  have hcopy:copyPrice ct (d+4)≤(d+4)*(3*W+4):=by
    unfold copyPrice
    rw [List.take_of_length_le (by simp [prices])]
    have h:=GridSiteClock.sum_bound (prices ct) (3*W+4) (by
      intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
      have hct:ct i≤W:=by
        unfold ct counts
        split
        · exact hs _
        · split
          · exact hC'
          · exact hT
      omega)
    simpa [prices] using h
  have hready:Bounded ready.stk L1:=by
    intro k
    cases k with
    | targets=>change (List.replicate C true).length≤L1;simp only [List.length_replicate,L1];omega
    | quota=>change (List.replicate T true).length≤L1;simp only [List.length_replicate,L1];omega
    | saved | rev=>exact Nat.zero_le _
    | core k=>
      have hk:=hbound k
      change (inputs initial.stk C T (.core k)).length≤L1
      cases k with
      | classData k=>exact hk.trans (by simp [L1,L0])
      | provision k=>cases k with
        | grid k=>exact hk.trans (by simp [L1,L0])
        | prep k=>cases k with
          | axis k=>cases k <;> first | exact Nat.zero_le _ | exact hk.trans (by simp [L1,L0])
          | targets | quota=>exact Nat.zero_le _
          | _=>exact hk.trans (by simp [L1,L0])
  have hpCore (k:GridRawClassProvisionLink.Bank d):out.stk (.core k)=b.stk k:=by
    have hh:=congrFun hp' k
    change (out.stk (.core k)).map id=b.stk k at hh
    simpa only [List.map_id] using hh
  refine ⟨out,copyPrice ct (d+4)+n+1,by change _≤T0+(d+4)*(3*W+4)+1;omega,h,hready,hl',hv',?_,?_,?_,?_,?_,?_,?_,?_,?_,hCout,hTout⟩
  · rw [hp'];exact hp
  · intro i;rw [hpCore];exact hA i
  · intro i;rw [hpCore];exact hRad i
  · rw [hpCore];exact hU
  · rw [hpCore];exact hTar
  · rw [hpCore];exact hRes
  · rw [hpCore];exact hNum
  · rw [hpCore];exact hCount
  · rw [hpCore];exact hInc
end SharpSparseBases.Algorithm.Binary.GridRawClassPrepare
