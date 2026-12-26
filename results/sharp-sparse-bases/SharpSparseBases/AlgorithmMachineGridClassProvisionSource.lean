module
public import SharpSparseBases.AlgorithmMachineGridClassProvisionLink
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridClassProvisionLink
open Turing ConditionalTM2 CountedStackCompiler StackLinker LocalOdometer
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
variable {d R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
set_option linter.unusedVariables false in
theorem encoded_class_source (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b)
    (hR:0<R) (hN:0<N) (hC:0<C) (hb:∀i,0<b i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀m p,p∈incidence m↔p∈E m) (remaining:Finset (Fin C)) (target:ℕ) (w:ℕ) (hw:0<w) (hfit:C<2^w)
    (hr:∀j,0<ClassGridDenseAxes.rad R N z j) (T U V:ℕ)
    (hU:∀i,GridSiteLoop.radices (chosen rz g (R:=R) (N:=N)) i≤U)
    (hV:∀i,GridGlobalTranspose.rad R N C i≤V) (hClass:∀j,ClassGridDenseAxes.rad R N z j≤V):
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
    ∃ n≤ClassDense.clock (d+2) V width capC w target es residual+prepPrice+
      GridSiteLoop.runPrice hH ss axes (chosen_pos rz g hR hN hb) es P U 0 cap+raw.length+marks.length+3+
      GridProjectedLoop.loopPrice rows+I.length+D.length+4+GridGlobalTranspose.runPrice rad V 0 (R*C*N)+D'.length+6,
      ∃ out:Cfg d,Ticks (TM2.step (machine d)) n
        ⟨some (.classData (.gen (.mask (CellMask.firstPhase (d+2))))),none,owners classIn.stk a⟩ out ∧
      out.l=none ∧ out.var=none ∧
      project (GridProvisionJoin.gridLayout d) (project (provisionLayout d) out.stk)=GridFinalProjection.owners gridOut
          (GridGlobalTranspose.owners (iterate (initialState (GridGlobalTranspose.odRad rad)) (R*C*N)) rad D [] D' []) :=by
  intro F hH axes ss es P cap raw marks L M rows G I D D' rad gridIn gridOut prepPrice r capC width residual static classIn a
  have hwidth:CellAddressRecount.width hH ss=width:=by
    unfold CellAddressRecount.width
    rw [CellAddressWriter.totalWidth]
    simp only [List.drop_zero,Nat.zero_add]
    change (List.ofFn ss).sum=(List.ofFn r).sum
    have he:r=(fun j=>ss j.rev):=class_rad_eq rz
    rw [he,ClassGridDenseAxes.ofFn_rev,List.sum_reverse]
  have hvalid:∀q∈es,∀c∈q,∀i∈c,i<width:=by rw [←hwidth];exact rawRequests_valid rz incidence
  have hres:es.length=residual.length:=by simp [es,residual,rawRequests,Recount.sourceRequests,Bitmap.mask_length]
  have hbfit:residual.length<2^w:=by simpa [residual,Bitmap.mask_length] using hfit
  obtain ⟨nc,hnc,hclass⟩:=ClassDense.encoded_dense r hr V w width target hClass hH residual es hvalid hres hw hbfit (fun box h=>ClassDense.allMasks_length r hr box h)
  obtain ⟨ng,hng,out,hgrid,hl,hv,hp⟩:=GridProvisionJoin.encoded_source_provisioned rz g hR hN hC hb E incidence hinc F T U V hU hV
  let s:=(ClassDense.cfg (K:=d+2) none (some false) (iterate (initialState r) capC) [] (ClassDense.denseTable r residual es target) static target).stk
  let b:GridProvisionJoin.Cfg d:=⟨some (provisionStart d),none,a⟩
  have hd:b.stk (.prep .dense)=s denseOwner:=by
    change LocalDense.table P (List.ofFn ss)=ClassDense.denseTable r residual es target
    exact (class_dense_word rz hr E incidence hinc remaining target).symm
  have hi:b.stk (.prep .incidence)=s incidenceOwner:=rfl
  obtain ⟨out',hh,hl',hv',hproj⟩:=joined classIn (.gen (.mask (CellMask.firstPhase (d+2)))) rfl s (some false) nc hclass b rfl rfl hd hi out hl hv ng hgrid
  refine ⟨nc+ng+2,?_,out',hh,hl',hv',?_⟩
  · change nc≤ClassDense.clock (d+2) V width capC w target es residual at hnc
    change ng≤prepPrice+GridSiteLoop.runPrice hH ss axes (chosen_pos rz g hR hN hb) es P U 0 cap+raw.length+marks.length+3+
      GridProjectedLoop.loopPrice rows+I.length+D.length+4+GridGlobalTranspose.runPrice rad V 0 (R*C*N)+D'.length+4 at hng
    omega
  · rw [hproj];exact hp
end SharpSparseBases.Algorithm.Binary.GridClassProvisionLink
