module
public import SharpSparseBases.AlgorithmMachineGridChosenProjectionCompact
public import SharpSparseBases.AlgorithmMachineGridChooseTape
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridChosenProvision
noncomputable section
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker
open CountedTapeShuttle (TapeCfg)
namespace Phase
deriving instance Fintype for GridChosenProvision.Phase
end Phase
instance {d a:ℕ}:Inhabited (Phase d a):=⟨.done⟩
private theorem stmt_support {d a:ℕ} (q:TM2.Stmt (Alphabet (d:=d) (a:=a)) (Phase d a) (Option Bool)):
    TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (d a:ℕ) (ha:0<a):∃ S,TM1.Supports (tr (machine d a ha)) S:=by
  have h:TM2.Supports (machine d a ha) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
theorem ordinary_run {d a:ℕ} (ha:0<a)
    (x y:TM2.Cfg (Alphabet (d:=d) (a:=a)) (Phase d a) (Option Bool))
    (n L T:ℕ) (h:Ticks (TM2.step (machine d a ha)) n x y) (hn:n≤T) (hL:Bounded x.stk L):
    ∃ z:TapeCfg Alphabet (Phase d a) (Option Bool),∃ t≤GridFinalProjection.tapeClock L T,TrCfg y z ∧
      Ticks (TM1.step (tr (machine d a ha))) t (packedTape L x) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run (machine d a ha) h (packedTape_related _ _ hL) _ 5 hL (stack_calls d a ha)
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold GridFinalProjection.tapeClock
  exact Nat.mul_le_mul hn (by omega)
def initialP (d U w W:ℕ):ℕ:=GridPrep.initialP d U w+W
def clockP (d a U w W:ℕ):ℕ:=GridPrep.price d a U w+GridProvision.provisionP d W+GridFinalProjection.clockP (d+2) W+2
theorem initial_bound {d a:ℕ} (s:GridPrep.Bank d a→List Bool) (C T U w W:ℕ) (inc:List Bool)
    (hs:Bounded s (GridPrep.initialP d U w)) (hC:C≤W) (hT:T≤W) (hi:inc.length≤W):
    Bounded (owners s C T inc) (initialP d U w W):=by
  intro k
  cases k with
  | inl k=>exact (hs k).trans (Nat.le_add_right _ _)
  | inr k=>cases k with
    | grid k=>simp [owners,extWords]
    | prep k=>cases k <;> simp [owners,extWords,GridProvision.tokens,initialP] <;> omega
open LocalOdometer SharpSparseBases.Algorithm WeightedGreedy GridChosenSource GridJobs GridSlotsLoop GridPrep GridSupportLookup GridProvisionJoin GridDynamicOwners GridCandidateMaster
variable {d a R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_chosen_projection_one_tape (Lims:Limits b z R N a) (rz:∀i,Z i≃Fin (z i)) (seed:GridDraw Z b)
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
    let x:TM2.Cfg (Alphabet (d:=d) (a:=a)) (Phase d a) (Option Bool):=
      ⟨some (.choose (GridPrep.startPhase d a)),none,owners (GridPrep.cfg none none (GridPrep.rawFrame b z R N Lims.w Lims.B Lims.RT (LocalDense.table P (List.ofFn ss)))).stk C T (Recount.recountWire es)⟩
    ∃ out, ∃ tape:TapeCfg Alphabet (Phase d a) (Option Bool),
      ∃ t≤GridFinalProjection.tapeClock (initialP d Lims.U Lims.w W) (clockP d a Lims.U Lims.w W),
      TrCfg ⟨none,none,out⟩ tape ∧ Ticks (TM1.step (tr (machine d a Lims.ha))) t (packedTape (initialP d Lims.U Lims.w W) x) tape ∧
        project (GridProvisionJoin.gridLayout d) (project (layout d a) out)=GridFinalProjection.owners gridOut
          (GridGlobalTranspose.owners (iterate (initialState (GridGlobalTranspose.odRad rad)) (R*C*N)) rad D [] D' [])  :=by
  intro S s g hH axes ss es P cap raw marks L M rows G I D D' rad gridIn gridOut prepPrice x
  obtain ⟨n,hn,out,ht,hout⟩:=encoded_chosen_projection_compact Lims rz seed hR hN hC hb E incidence hinc F T W hR' hN' hC' hT hs hU hw
  have hb' : Bounded ((GridPrep.cfg (d:=d) (a:=a) (some (GridPrep.startPhase d a)) none (GridPrep.rawFrame b z R N Lims.w Lims.B Lims.RT (LocalDense.table P (List.ofFn ss)))).stk) (GridPrep.initialP d Lims.U Lims.w):=by
    have hd:=GridJobIteration.source_data_bound F rz Lims.U Lims.hsize Lims.hR Lims.hN
    rw [show ss=LocalGridLookup.rad d R N z from size_rad rz]
    exact GridPrep.raw_initial_bound b z R N Lims.w Lims.B Lims.RT Lims.U _ Lims.hR Lims.hN Lims.hslots Lims.hsize hd
  have hx:Bounded x.stk (initialP d Lims.U Lims.w W):=initial_bound _ C T Lims.U Lims.w W _ hb' hC' hT hw
  obtain ⟨tape,t,hp,hrel,htrace⟩:=ordinary_run Lims.ha x ⟨none,none,out⟩ n _ _ ht hn hx
  exact ⟨out,tape,t,hp,hrel,htrace,hout⟩
end
end SharpSparseBases.Algorithm.Binary.GridChosenProvision
