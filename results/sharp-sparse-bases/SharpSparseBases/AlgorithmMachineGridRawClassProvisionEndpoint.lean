module
public import SharpSparseBases.AlgorithmMachineGridRawClassProvisionLink
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRawClassProvisionLink
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker LocalOdometer
open CountedTapeShuttle (TapeCfg)
open GridClassProvisionLink (classP class_clock_bound)
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
noncomputable section
instance {d:ℕ}:Inhabited (Phase d):=⟨.done⟩
deriving instance Fintype for Phase
private theorem stmt_support {d:ℕ} (q:Stmt d):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (d:ℕ):∃ S,TM1.Supports (tr (machine d)) S:=by
  have h:TM2.Supports (machine d) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports (machine d) h⟩
theorem ordinary_run {d:ℕ} (a b:Cfg d) (n L T:ℕ) (h:Ticks (TM2.step (machine d)) n a b) (hn:n≤T) (hL:Bounded a.stk L):
    ∃ z:TapeCfg Alphabet (Phase d) Reg,∃ t≤GridFinalProjection.tapeClock L T,TrCfg b z ∧
      Ticks (TM1.step (tr (machine d))) t (packedTape L a) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run (machine d) h (packedTape_related _ _ hL) _ 5 hL (stack_calls d)
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold GridFinalProjection.tapeClock
  exact Nat.mul_le_mul hn (by omega)
theorem input_bound {d:ℕ} (a:ClassRawQuery.Bank (d+2)→List Bool) (b:GridProvisionJoin.Bank d→List Bool) (A B:ℕ)
    (ha:Bounded a A) (hb:Bounded b B):Bounded (owners a b) (A+B):=by
  intro k;cases k with
  | classData j=>exact (ha j).trans (by omega)
  | provision j=>cases j with
    | prep j=>cases j <;> first | exact Nat.zero_le _ | (exact (hb (.prep _)).trans (by omega))
    | grid j=>exact (hb (.grid j)).trans (by omega)
def rawClassPrepP (H W:ℕ):ℕ:=2*W+3+H*(W*(6*W+11)+3)+2+H*(3*W+4)+2
theorem rawClassPrep_bound {H:ℕ} (r:Fin H→ℕ) (W w:ℕ) (hr:∀i,r i≤W) (hw:w≤W):
    ClassRawStatic.price r w+ClassRawQuery.copyPrice r 0+2≤rawClassPrepP H W:=by
  have hA:=GridSiteClock.sum_bound (AuxiliaryCostWire.prices r (bits w 0) (bits w 0)) (W*(6*W+11)+3) (by
    intro a ha
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha
    unfold RepeatWeightField.price
    have hi:=hr i
    have he:(AuxiliaryCostWire.wordAt i (bits w 0) (bits w 0)).length=w:=by simp [AuxiliaryCostWire.wordAt,bits_length]
    rw [he]
    gcongr)
  have hB:=GridSiteClock.sum_bound ((List.ofFn r).map fun a=>3*(a-1)+4) (3*W+4) (by
    intro a ha
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
    have hi:=hr i;omega)
  simp only [AuxiliaryCostWire.prices,List.length_ofFn] at hA
  simp only [List.length_map,List.length_ofFn] at hB
  unfold ClassRawStatic.price AuxiliaryCostWire.price ClassRawQuery.copyPrice rawClassPrepP
  simp only [List.drop_zero]
  unfold AuxiliaryCostWire.prices
  omega
variable {d R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
set_option linter.unusedVariables false in
theorem encoded_raw_class_source_one_tape (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b)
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
    let initial:Cfg d:=⟨some (.classData (.prep (.copy (.read true)))),none,owners classIn.stk a⟩
    let L0:=5*W+GridFinalProjection.inputP (d+2) W
    let T0:=rawClassPrepP (d+2) W+classP (d+2) W+GridProvision.provisionP d W+GridFinalProjection.clockP (d+2) W+3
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
  have hwidthEq:CellAddressRecount.width hH ss=width:=by
    unfold CellAddressRecount.width
    rw [CellAddressWriter.totalWidth]
    simp only [List.drop_zero,Nat.zero_add]
    change (List.ofFn ss).sum=(List.ofFn r).sum
    have he:r=(fun j=>ss j.rev):=class_rad_eq rz
    rw [he,ClassGridDenseAxes.ofFn_rev,List.sum_reverse]
  have hvalid:∀q∈es,∀c∈q,∀i∈c,i<width:=by rw [←hwidthEq];exact rawRequests_valid rz incidence
  have hresEq:es.length=residual.length:=by simp [es,residual,rawRequests,Recount.sourceRequests,Bitmap.mask_length]
  have hbfit:residual.length<2^w:=by simpa [residual,Bitmap.mask_length] using hfit
  obtain ⟨nc,hnc,s,hclass,hD,_,_,hS,_⟩:=ClassRawQuery.encoded_query r hr W w target hClass hH es residual hvalid hresEq hw hbfit
  obtain ⟨ng,hng,out0,hgrid,hl0,hv0,hp0⟩:=GridProvisionJoin.encoded_source_provisioned rz g hR hN hC hb E incidence hinc F T W W hU hV
  let B:GridProvisionJoin.Cfg d:=⟨some (provisionStart d),none,a⟩
  have hd:B.stk (.prep .dense)=s denseOwner:=by
    change LocalDense.table P (List.ofFn ss)=s (ClassRawQuery.denseKey (d+2))
    rw [hD]
    exact (class_dense_word rz hr E incidence hinc remaining target).symm
  have hi':B.stk (.prep .incidence)=s incidenceOwner:=by
    change Recount.recountWire es=s (.static .incidence)
    rw [hS];rfl
  obtain ⟨out,h,hl,hv,hp⟩:=joined classIn (.prep (.copy (.read true))) rfl s (some false) nc hclass B rfl rfl hd hi' out0 hl0 hv0 ng hgrid
  have hp':project (GridProvisionJoin.gridLayout d) (project (provisionLayout d) out.stk)=GridFinalProjection.owners gridOut
          (GridGlobalTranspose.owners (iterate (initialState (GridGlobalTranspose.odRad rad)) (R*C*N)) rad D [] D' []):=by rw [hp];exact hp0
  have hc:=class_clock_bound (d+2) W w width target capC es residual hw' hwidth htarget hcap hreq hi hres
  have hprep:=GridProvision.price_bound ss (fun i=>(axes i).length) axes C T W hs ha hfit' ha hC' hT
  have hclock:=GridFinalProjection.clock_bound rz g hR hN hC hb E incidence F T W hR' hN' hC' hT hs ha hi
  have hdata:(LocalDense.table P (List.ofFn ss)).length≤W^(d+2):=by
    have h:=GridSiteClock.prod_bound (List.ofFn ss) W (by intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact hs i)
    simpa [LocalDense.table,LocalDense.keys_length] using h
  have hclassInput:Bounded classIn.stk (5*W):=
    bound_mono (ClassRawQuery.input_bound r W w target hClass es residual) (by
      unfold ClassRawQuery.inputSize
      have hwire:(Recount.recountWire es).length≤W:=hi
      omega)
  have hbound:Bounded initial.stk L0:=input_bound classIn.stk a _ _ hclassInput
    (GridProvisionJoin.input_bound ss axes C T W (Recount.recountWire es) (LocalDense.table P (List.ofFn ss)) hs ha hfit' hC' hT hi hdata)
  have hprice:nc+ng+2≤T0:=by
    have hraw:=rawClassPrep_bound r W w hClass hw'
    change nc≤ClassRawStatic.price r w+ClassRawQuery.copyPrice r 0+1+ClassDense.clock (d+2) W width capC w target es residual+1 at hnc
    change GridSiteLoop.runPrice hH ss axes (chosen_pos rz g hR hN hb) es P W 0 cap+raw.length+marks.length+3+
      GridProjectedLoop.loopPrice rows+I.length+D.length+4+GridGlobalTranspose.runPrice rad W 0 (R*C*N)+D'.length+3≤GridFinalProjection.clockP (d+2) W at hclock
    change ng≤GridProvision.price ss (fun i=>(axes i).length) axes C T+GridSiteLoop.runPrice hH ss axes (chosen_pos rz g hR hN hb) es P W 0 cap+raw.length+marks.length+3+
      GridProjectedLoop.loopPrice rows+I.length+D.length+4+GridGlobalTranspose.runPrice rad W 0 (R*C*N)+D'.length+4 at hng
    change nc+ng+2≤rawClassPrepP (d+2) W+classP (d+2) W+GridProvision.provisionP d W+GridFinalProjection.clockP (d+2) W+3
    omega
  obtain ⟨z,t,ht,hz,htrace⟩:=ordinary_run initial out (nc+ng+2) L0 T0 h hprice hbound
  exact ⟨out,z,t,ht,hz,htrace,hl,hv,hp'⟩
end
end SharpSparseBases.Algorithm.Binary.GridRawClassProvisionLink
