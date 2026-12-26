module
public import SharpSparseBases.AlgorithmMachineGridProvision
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridProvisionJoin
open Turing ConditionalTM2 CountedStackCompiler StackLinker LocalOdometer
inductive Bank (d:ℕ)| prep (k:GridProvision.Bank d)| grid (k:GridFinalProjection.Bank (d+2))
deriving DecidableEq,Fintype
inductive Phase (d:ℕ)| prep (p:GridProvision.Phase d)| grid (p:GridFinalProjection.Phase (d+2)) | done
abbrev Alphabet {d:ℕ} (_:Bank d):=Bool
abbrev Reg:=Option Bool
abbrev Stmt d:=TM2.Stmt (Alphabet (d:=d)) (Phase d) Reg
abbrev Cfg d:=TM2.Cfg (Alphabet (d:=d)) (Phase d) Reg
def prepLayout (d:ℕ):Layout (GridProvision.Alphabet (d:=d)) (Alphabet (d:=d)):=⟨⟨Bank.prep,fun _ _ h=>Bank.prep.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def fanDst {d:ℕ} (j:GridTemplatePlan.Dest (d+2)):Bank d:=.prep (.fan (.dest (GridTemplatePlan.destEquiv (d+2) j)))
noncomputable def gridSlot {d:ℕ}:GridFinalProjection.Bank (d+2)→Bank d
 | .grid (.site (.core (.site (.select (.axis i)))))=>.prep (.axis (.axis i))
 | .grid (.site (.core (.site (.marks (.addr (.size i))))))=>.prep (.axis (.size i))
 | .grid (.site (.core (.site (.marks (.read .incidence)))))=>.prep .incidence
 | .grid (.site (.core (.site (.hit .data))))=>.prep .dense
 | .grid (.site (.hi j))=>fanDst (.siteHi j)
 | .grid (.projection (.stage (.chunk true .count)))=>.prep (.prod (GridNumericProducts.LOwner (by omega : 0<d+1)))
 | .grid (.projection (.stage (.chunk false .count)))=>.prep (.prod .markWidth)
 | .grid (.projection (.stage (.template j)))=>fanDst (.template j)
 | .perm (.read (.addr (.radix j)))=>fanDst (.permRad j)
 | .perm (.hi j)=>fanDst (.permHi j)
 | k=>.grid k
noncomputable def unGrid {d:ℕ}:Bank d→GridFinalProjection.Bank (d+2)
 | .grid k=>k
 | .prep (.axis (.axis i))=>.grid (.site (.core (.site (.select (.axis i)))))
 | .prep (.axis (.size i))=>.grid (.site (.core (.site (.marks (.addr (.size i))))))
 | .prep .incidence=>.grid (.site (.core (.site (.marks (.read .incidence)))))
 | .prep .dense=>.grid (.site (.core (.site (.hit .data))))
 | .prep (.prod (.acc _))=>.grid (.projection (.stage (.chunk true .count)))
 | .prep (.prod .markWidth)=>.grid (.projection (.stage (.chunk false .count)))
 | .prep (.fan (.dest j))=>GridTemplatePlan.destSlot ((GridTemplatePlan.destEquiv (d+2)).symm j)
 | _=>.perm .out
theorem unGrid_fan {d:ℕ} (j:GridTemplatePlan.Dest (d+2)):unGrid (fanDst j)=GridTemplatePlan.destSlot j:=by simp [unGrid,fanDst]
theorem unGrid_left {d:ℕ}:Function.LeftInverse (unGrid (d:=d)) gridSlot:=by
  intro k
  cases k with
  | perm j=>cases j with
    | read j=>cases j with
      | addr j=>cases j <;> first | rfl | simp [gridSlot,unGrid_fan,GridTemplatePlan.destSlot]
      | _=>rfl
    | hi j=>simp [gridSlot,unGrid_fan,GridTemplatePlan.destSlot]
    | _=>rfl
  | grid j=>cases j with
    | site j=>cases j with
      | core j=>cases j with
        | site j=>cases j with
          | select j=>cases j <;> rfl
          | marks j=>cases j with
            | addr j=>cases j <;> rfl
            | read j=>cases j <;> rfl
          | hit j=>cases j <;> rfl
        | _=>rfl
      | hi j=>simp [gridSlot,unGrid_fan,GridTemplatePlan.destSlot]
      | _=>rfl
    | projection j=>cases j with
      | stage j=>cases j with
        | chunk side j=>cases side <;> cases j <;> rfl
        | template j=>simp [gridSlot,unGrid_fan,GridTemplatePlan.destSlot]
        | _=>rfl
      | _=>rfl
noncomputable def gridLayout (d:ℕ):Layout (GridFinalProjection.Alphabet (H:=d+2)) (Alphabet (d:=d)):=⟨⟨gridSlot,unGrid_left.injective⟩,fun _=>Equiv.refl Bool⟩
def startGrid (d:ℕ):GridFinalProjection.Phase (d+2):=.grid (.site (GridSiteLoop.start (by omega)))
noncomputable def machine (d:ℕ):Phase d→Stmt d
 | .prep p=>relocate (prepLayout d) Phase.prep (fun _=>.grid (startGrid d)) (GridProvision.machine d p)
 | .grid p=>relocate (gridLayout d) Phase.grid (fun _=>.done) (GridFinalProjection.machine (by omega : 0<d+2) p)
 | .done=>.halt
def owners {d:ℕ} (s:GridProvision.Bank d→List Bool):Bank d→List Bool | .prep k=>s k | .grid _=>[]
theorem stack_calls (d:ℕ) (p:Phase d):stackCalls (machine d p)≤5:=by
  cases p with
  | prep p=>rw [machine,relocate_calls];exact Nat.le_trans (GridProvision.stack_calls d p) (by decide)
  | grid p=>rw [machine,relocate_calls];exact GridFinalProjection.stack_calls _ p
  | done=>simp [machine,stackCalls]
theorem joined {d:ℕ} (a:GridProvision.Cfg d) (p:GridProvision.Phase d) (ha:a.l=some p) (s:GridProvision.Bank d→List Bool) (n:ℕ)
    (hprep:Ticks (TM2.step (GridProvision.machine d)) n a ⟨none,none,s⟩)
    (b:GridFinalProjection.Cfg (d+2)) (hb:b.l=some (startGrid d)) (hv:b.var=none)
    (hview:project (gridLayout d) (owners s)=b.stk)
    (c:GridFinalProjection.Cfg (d+2)) (hl:c.l=none) (hz:c.var=none) (m:ℕ)
    (hgrid:Ticks (TM2.step (GridFinalProjection.machine (by omega : 0<d+2))) m b c):
    ∃ out:Cfg d,Ticks (TM2.step (machine d)) (n+m+1) ⟨some (.prep p),a.var,owners a.stk⟩ out ∧ out.l=none ∧ out.var=none ∧
      project (gridLayout d) out.stk=c.stk:=by
  have hr:Related (prepLayout d) Phase.prep (fun _=>.grid (startGrid d)) a ⟨some (.prep p),a.var,owners a.stk⟩:=by
    refine ⟨by simp [Label,ha],rfl,?_⟩;funext k;change (a.stk k).map id=_;rw [List.map_id]
  obtain ⟨s0,h0,hp,hf⟩:=halt_to_next (prepLayout d) Phase.prep (fun _=>.grid (startGrid d)) (GridProvision.machine d) (machine d) (fun _=>rfl) hprep hr
  have he:s0=owners s:=by
    funext k;cases k with
    | prep j=>have hh:=congrFun hp j;change (s0 (.prep j)).map id=_ at hh;simpa [owners] using hh
    | grid j=>rw [hf _ (by intro k;cases k <;> simp [prepLayout])];rfl
  subst s0
  have hr1:Related (gridLayout d) (@Phase.grid d) (fun _=>.done) b ⟨some (.grid (startGrid d)),none,owners s⟩:=⟨by simp [Label,hb],hv.symm,hview⟩
  have hc:c=⟨none,none,c.stk⟩:=by cases c;simp_all
  have hgrid':Ticks (TM2.step (GridFinalProjection.machine (by omega : 0<d+2))) m b ⟨none,none,c.stk⟩:=by rw [←hc];exact hgrid
  obtain ⟨s1,h1,hp1,_⟩:=halt_to_next (gridLayout d) Phase.grid (fun _=>.done) (GridFinalProjection.machine (by omega : 0<d+2)) (machine d) (fun _=>rfl) hgrid' hr1
  have h2:TM2.step (machine d) ⟨some .done,none,s1⟩=some ⟨none,none,s1⟩:=rfl
  exact ⟨⟨none,none,s1⟩,ticks_join (ticks_join h0 h1) (ticks_one h2),rfl,rfl,hp1⟩
theorem fan_get {d:ℕ} (sizes counts:Fin (d+2)→ℕ) (axes:Fin (d+2)→List ℕ) (C T:ℕ) (inc dense:List Bool) (j:GridTemplatePlan.Dest (d+2)):
    owners (GridProvision.preparedOwners sizes counts axes C T inc dense) (fanDst j)=
      GridProvision.tokens (GridTemplatePlan.destVal (by omega : 0<d+2) sizes counts C T (counts (Fin.last (d+1))*C) j):=by
  simp [fanDst,owners,GridProvision.preparedOwners]
set_option linter.unusedSimpArgs false in
theorem prepared_view {d:ℕ} (sizes:Fin (d+2)→ℕ) (axes:Fin (d+2)→List ℕ) (E:List Recount.Request) (P:List ℕ→Bool)
    (R N C T L:ℕ) (hR:sizes 0=R) (hN:sizes (Fin.last (d+1))=N)
    (hLen:(axes (Fin.last (d+1))).length=N) (hL:GridNumericProducts.L (fun j:Fin (d+1)=>(axes j.succ).length)=L):
    let hH:0<d+2:=by omega
    let rad:=GridGlobalTranspose.rad R N C
    project (gridLayout d) (owners (GridProvision.preparedOwners sizes (fun i=>(axes i).length) axes C T (Recount.recountWire E) (LocalDense.table P (List.ofFn sizes))))=
      GridFinalProjection.owners
        (GridSiteProjectionJoin.owners
          (GridSiteLoop.owners hH (initialState (GridSiteLoop.radices axes)) sizes axes E P [] [] [] [])
          (GridProjectedLoop.owners (GridProjectedStage.owners N C T L (L*C) [] [] [] []) [] []))
        (GridGlobalTranspose.owners (initialState (GridGlobalTranspose.odRad rad)) rad [] [] [] []) :=by
  intro hH rad
  funext k
  change ((owners (GridProvision.preparedOwners sizes (fun i=>(axes i).length) axes C T (Recount.recountWire E) (LocalDense.table P (List.ofFn sizes)))) (gridSlot k)).map id=_
  rw [List.map_id]
  have hcol:GridTemplatePlan.col hH=Fin.last (d+1):=by apply Fin.ext; rfl
  cases k with
  | perm j=>cases j with
    | read j=>cases j with
      | addr j=>cases j with
        | radix i=>
          rw [show gridSlot (GridFinalProjection.Bank.perm (.read (.addr (.radix i))))=fanDst (.permRad i) from rfl,fan_get]
          fin_cases i <;> simp [GridTemplatePlan.destVal,GridTemplatePlan.routeSource,GridTemplatePlan.trimDest,GridTemplatePlan.sourceVal,GridTemplatePlan.row,hcol,hR,hN,GridProvision.tokens,GridFinalProjection.owners,GridGlobalTranspose.owners,LocalAddressLookup.owners,LocalAddressChain.owners,LocalAddressChain.tokens,LocalUnaryAddress.tokens,rad,GridGlobalTranspose.rad]
        | digit i=>rfl
        | acc p=>cases p <;> rfl
        | scratch=>rfl
      | _=>rfl
    | hi i=>
      rw [show gridSlot (GridFinalProjection.Bank.perm (.hi i))=fanDst (.permHi i) from rfl,fan_get]
      fin_cases i <;> simp [GridTemplatePlan.destVal,GridTemplatePlan.routeSource,GridTemplatePlan.trimDest,GridTemplatePlan.sourceVal,GridTemplatePlan.row,hcol,hR,hN,GridProvision.tokens,GridFinalProjection.owners,GridGlobalTranspose.owners,GridGlobalTranspose.odRad,GridGlobalTranspose.slotAxis,initialState,rad,GridGlobalTranspose.rad]
    | _=>rfl
  | grid j=>cases j with
    | site j=>cases j with
      | core j=>cases j with
        | site j=>cases j with
          | select j=>cases j <;> rfl
          | marks j=>cases j with
            | addr j=>cases j <;> rfl
            | read j=>cases j with
              | mask j=>cases j <;> rfl
              | read j=>cases j with
                | read j=>cases j <;> rfl
                | _=>rfl
              | _=>rfl
          | hit j=>cases j with
            | addr j=>cases j <;> first | rfl | (rename_i p;cases p <;> rfl)
            | _=>rfl
        | _=>rfl
      | hi j=>
        rw [show gridSlot (GridFinalProjection.Bank.grid (.site (.hi j)))=fanDst (.siteHi j) from rfl,fan_get]
        simp [GridTemplatePlan.destVal,GridTemplatePlan.routeSource,GridTemplatePlan.trimDest,GridTemplatePlan.sourceVal,GridProvision.tokens,GridFinalProjection.owners,GridSiteProjectionJoin.owners,GridSiteLoop.owners,GridSiteLoop.radices,initialState]
      | _=>rfl
    | projection j=>cases j with
      | stage j=>cases j with
        | chunk side j=>
          cases side <;> cases j <;> try rfl
          all_goals simp [gridSlot,owners,GridProvision.preparedOwners,GridProvision.productOwners,GridNumericProducts.owners,GridNumericProducts.LOwner,hL,GridFinalProjection.owners,GridSiteProjectionJoin.owners,GridProjectedLoop.owners,GridProjectedStage.owners,GridRowChunk.tokens,GridNumericProducts.tokens]
        | template j=>
          rw [show gridSlot (GridFinalProjection.Bank.grid (.projection (.stage (.template j))))=fanDst (.template j) from rfl,fan_get]
          fin_cases j <;> simp [GridTemplatePlan.destVal,GridTemplatePlan.routeSource,GridTemplatePlan.trimDest,GridTemplatePlan.sourceVal,hcol,hN,hLen,GridProvision.tokens,GridFinalProjection.owners,GridSiteProjectionJoin.owners,GridProjectedLoop.owners,GridProjectedStage.owners,GridProjectedStage.templates,GridRetainMask.tokens,GridTrimMask.tokens,GridMaskMarks.tokens,GridFoldOr.tokens]
        | _=>rfl
      | _=>rfl
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
variable {d R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_source_provisioned (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b)
    (hR:0<R) (hN:0<N) (hC:0<C) (hb:∀i,0<b i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀m p,p∈incidence m↔p∈E m) (F:Finset (GridCell (Fin R) (Fin N) Z)) (T U V:ℕ)
    (hU:∀i,GridSiteLoop.radices (chosen rz g (R:=R) (N:=N)) i≤U)
    (hV:∀i,GridGlobalTranspose.rad R N C i≤V):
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
    ∃ n≤prepPrice+GridSiteLoop.runPrice hH ss axes (chosen_pos rz g hR hN hb) es P U 0 cap+raw.length+marks.length+3+
      GridProjectedLoop.loopPrice rows+I.length+D.length+4+
      GridGlobalTranspose.runPrice rad V 0 (R*C*N)+D'.length+4,
      ∃ out:Cfg d,Ticks (TM2.step (machine d)) n
        ⟨some (.prep (.axis (.select ⟨0,hH⟩))),none,owners (GridProvision.inputOwners ss axes C T (Recount.recountWire es) (LocalDense.table P (List.ofFn ss)))⟩ out ∧
        out.l=none ∧ out.var=none ∧
        project (gridLayout d) out.stk=GridFinalProjection.owners gridOut
          (GridGlobalTranspose.owners (iterate (initialState (GridGlobalTranspose.odRad rad)) (R*C*N)) rad D [] D' []) :=by
  intro hH axes ss es P cap raw marks L M rows G I D D' rad gridIn gridOut prepPrice
  have he:GridAxisPrepare.outAxes ss axes=axes:=GridAxisPrepare.chosen_out (R:=R) (N:=N) rz g
  have hprep:=GridProvision.encoded ss axes C T (Recount.recountWire es) (LocalDense.table P (List.ofFn ss)) none
  rw [he] at hprep
  obtain ⟨n,hn,hgrid⟩:=GridFinalProjection.encoded_source rz g hR hN hC hb E incidence hinc F T U V hU hV
  have hsizeR:ss 0=R:=by simp [ss,sizes,CellAddressWriter.axisLengths,labels]
  have hsizeN:ss (Fin.last (d+1))=N:=by simp [ss,sizes,CellAddressWriter.axisLengths,labels]
  have hlen: (axes (Fin.last (d+1))).length=N:=by simp [axes,chosen]
  have hprod:GridNumericProducts.L (fun j:Fin (d+1)=>(axes j.succ).length)=L:=GridAxisPrepare.length_product rz g
  let s:=GridProvision.preparedOwners ss (fun i=>(axes i).length) axes C T (Recount.recountWire es) (LocalDense.table P (List.ofFn ss))
  let a:GridProvision.Cfg d:=⟨some (.axis (.select ⟨0,hH⟩)),none,GridProvision.inputOwners ss axes C T (Recount.recountWire es) (LocalDense.table P (List.ofFn ss))⟩
  let b:GridFinalProjection.Cfg (d+2):=⟨some (startGrid d),none,GridFinalProjection.owners gridIn (GridGlobalTranspose.owners (initialState (GridGlobalTranspose.odRad rad)) rad [] [] [] [])⟩
  let c:GridFinalProjection.Cfg (d+2):=⟨none,none,GridFinalProjection.owners gridOut (GridGlobalTranspose.owners (iterate (initialState (GridGlobalTranspose.odRad rad)) (R*C*N)) rad D [] D' [])⟩
  have hview:project (gridLayout d) (owners s)=b.stk:=prepared_view ss axes es P R N C T L hsizeR hsizeN hlen hprod
  obtain ⟨out,ht,hl,hv,hp⟩:=joined a (.axis (.select ⟨0,hH⟩)) rfl s prepPrice hprep b rfl rfl hview c rfl rfl n hgrid
  refine ⟨prepPrice+n+1,?_,out,ht,hl,hv,hp⟩
  change n≤GridSiteLoop.runPrice hH ss axes (chosen_pos rz g hR hN hb) es P U 0 cap+raw.length+marks.length+3+
    GridProjectedLoop.loopPrice rows+I.length+D.length+4+GridGlobalTranspose.runPrice rad V 0 (R*C*N)+D'.length+3 at hn
  omega
end SharpSparseBases.Algorithm.Binary.GridProvisionJoin
