module
public import SharpSparseBases.AlgorithmMachineGridGlobalTransposeMeaning
public import SharpSparseBases.AlgorithmMachineGridSiteProjectionJoin
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridFinalProjection
open Turing ConditionalTM2 CountedStackCompiler StackLinker LocalOdometer
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
abbrev GridBank H:=GridSiteProjectionJoin.Bank H
inductive Bank (H:ℕ) | grid (k:GridBank H) | perm (k:GridGlobalTranspose.Bank)
deriving DecidableEq,Fintype
inductive Phase (H:ℕ) | grid (p:GridSiteProjectionJoin.Phase H) | perm (p:GridGlobalTranspose.Phase) | done
abbrev Alphabet {H:ℕ} (_:Bank H):=Bool
abbrev Reg:=Option Bool
abbrev Stmt H:=TM2.Stmt (Alphabet (H:=H)) (Phase H) Reg
abbrev Cfg H:=TM2.Cfg (Alphabet (H:=H)) (Phase H) Reg
def markOwner {H:ℕ}:GridBank H:=.projection .outM
def dataOwner:GridGlobalTranspose.Bank:=.read .data
def gridLayout {H:ℕ}:Layout (GridSiteProjectionJoin.Alphabet (H:=H)) (Alphabet (H:=H)):=⟨⟨Bank.grid,fun _ _ h=>Bank.grid.inj h⟩,fun _=>Equiv.refl Bool⟩
def permSlot {H:ℕ}:GridGlobalTranspose.Bank→Bank H
 | .read .data=>.grid markOwner
 | k=>.perm k
def unPerm {H:ℕ}:Bank H→GridGlobalTranspose.Bank
 | .grid (.projection .outM)=>dataOwner
 | .perm k=>k
 | _=>.out
theorem unPerm_left {H:ℕ}:Function.LeftInverse (unPerm (H:=H)) permSlot:=by
  intro k
  cases k with
  | read j=>cases j <;> rfl
  | hi j | rev | out=>rfl
def permLayout {H:ℕ}:Layout GridGlobalTranspose.Alphabet (Alphabet (H:=H)):=⟨⟨permSlot,unPerm_left.injective⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine {H:ℕ} (hH:0<H):Phase H→Stmt H
 | .grid p=>relocate gridLayout Phase.grid (fun _=>.perm GridGlobalTranspose.start) (GridSiteProjectionJoin.machine hH p)
 | .perm p=>relocate permLayout Phase.perm (fun _=>.done) (GridGlobalTranspose.machine p)
 | .done=>.halt
def owners {H:ℕ} (g:GridBank H→List Bool) (p:GridGlobalTranspose.Bank→List Bool):Bank H→List Bool
 | .grid k=>g k | .perm (.read .data)=>[] | .perm k=>p k
theorem stack_calls {H:ℕ} (hH:0<H) (p:Phase H):stackCalls (machine hH p)≤5:=by
  cases p with
  | grid p=>rw [machine,relocate_calls];exact GridSiteProjectionJoin.stack_calls hH p
  | perm p=>rw [machine,relocate_calls];exact Nat.le_trans (GridGlobalTranspose.stack_calls p) (by decide)
  | done=>simp [machine,stackCalls]
theorem joined {H:ℕ} (hH:0<H) (a:GridSiteProjectionJoin.Cfg H) (p0:GridSiteProjectionJoin.Phase H)
    (ha:a.l=some p0) (g:GridBank H→List Bool) (n:ℕ)
    (hg:Ticks (TM2.step (GridSiteProjectionJoin.machine hH)) n a ⟨none,none,g⟩)
    (b:GridGlobalTranspose.Cfg) (hb:b.l=some GridGlobalTranspose.start) (hv:b.var=none)
    (hdata:b.stk dataOwner=g markOwner)
    (q:GridGlobalTranspose.Bank→List Bool) (hq:q dataOwner=g markOwner) (m:ℕ)
    (ht:Ticks (TM2.step GridGlobalTranspose.machine) m b ⟨none,none,q⟩):
    Ticks (TM2.step (machine hH)) (n+m+1) ⟨some (.grid p0),a.var,owners a.stk b.stk⟩
      ⟨none,none,owners g q⟩ :=by
  have hr:Related gridLayout Phase.grid (fun _=>.perm GridGlobalTranspose.start) a ⟨some (.grid p0),a.var,owners a.stk b.stk⟩:=by
    refine ⟨by simp [Label,ha],rfl,?_⟩;funext k;change (a.stk k).map id=_;rw [List.map_id]
  obtain ⟨s0,h0,hp,hf⟩:=halt_to_next gridLayout Phase.grid (fun _=>.perm GridGlobalTranspose.start) (GridSiteProjectionJoin.machine hH) (machine hH) (fun _=>rfl) hg hr
  have he:s0=owners g b.stk:=by
    funext k
    cases k with
    | grid j=>have h:=congrFun hp j;change (s0 (.grid j)).map id=_ at h;simpa [owners] using h
    | perm j=>rw [hf _ (by intro k;cases k <;> simp [gridLayout])];cases j with | read j=>cases j <;> rfl | hi j | rev | out=>rfl
  subst s0
  have hr1:Related (permLayout (H:=H)) (@Phase.perm H) (fun _=>.done) b ⟨some (.perm GridGlobalTranspose.start),none,owners g b.stk⟩:=by
    refine ⟨by simp [Label,hb],hv.symm,?_⟩
    funext k
    change ((owners g b.stk) (permSlot k)).map id=_;rw [List.map_id]
    cases k with
    | read j=>cases j <;> first | rfl | exact hdata.symm
    | hi j | rev | out=>rfl
  obtain ⟨s1,h1,hp1,hf1⟩:=halt_to_next permLayout Phase.perm (fun _=>.done) GridGlobalTranspose.machine (machine hH) (fun _=>rfl) ht hr1
  have hp' (k:GridGlobalTranspose.Bank):s1 (permSlot k)=q k:=by
    have h:=congrFun hp1 k;change (s1 (permSlot k)).map id=_ at h;simpa using h
  have he1:s1=owners g q:=by
    funext k
    by_cases hk:∃j,k=permSlot j
    · obtain ⟨j,rfl⟩:=hk
      rw [hp']
      cases j with
      | read j=>cases j <;> first | rfl | exact hq
      | hi j | rev | out=>rfl
    · rw [hf1 _ (by intro j h;exact hk ⟨j,h⟩)]
      cases k with
      | grid j=>rfl
      | perm j=>cases j with
        | read j=>cases j with
          | data=>rfl
          | addr j=>exact False.elim (hk ⟨.read (.addr j),rfl⟩)
          | width=>exact False.elim (hk ⟨.read .width,rfl⟩)
          | work=>exact False.elim (hk ⟨.read .work,rfl⟩)
          | reversed=>exact False.elim (hk ⟨.read .reversed,rfl⟩)
          | out=>exact False.elim (hk ⟨.read .out,rfl⟩)
        | hi j=>exact False.elim (hk ⟨.hi j,rfl⟩)
        | rev=>exact False.elim (hk ⟨.rev,rfl⟩)
        | out=>exact False.elim (hk ⟨.out,rfl⟩)
  subst s1
  have h2:TM2.step (machine hH) ⟨some .done,none,owners g q⟩=some ⟨none,none,owners g q⟩:=rfl
  exact ticks_join (ticks_join h0 h1) (ticks_one h2)
variable {d R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_source (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b)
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
    let gridIn:=GridSiteProjectionJoin.owners
        (GridSiteLoop.owners hH (initialState (GridSiteLoop.radices axes)) ss axes es P [] [] [] [])
        (GridProjectedLoop.owners (GridProjectedStage.owners N C T L M [] [] [] []) [] [])
    let gridOut:=GridSiteProjectionJoin.result
        (GridSiteLoop.owners hH (iterate (initialState (GridSiteLoop.radices axes)) cap) ss axes es P [] [] raw marks)
        (GridProjectedLoop.owners (GridProjectedStage.owners N C T L M [] [] [] []) I D)
    ∃ n≤GridSiteLoop.runPrice hH ss axes (chosen_pos rz g hR hN hb) es P U 0 cap+raw.length+marks.length+3+
      GridProjectedLoop.loopPrice rows+I.length+D.length+4+
      GridGlobalTranspose.runPrice rad V 0 (R*C*N)+D'.length+3,
      Ticks (TM2.step (machine hH)) n
      ⟨some (.grid (.site (GridSiteLoop.start hH))),none,owners gridIn
        (GridGlobalTranspose.owners (initialState (GridGlobalTranspose.odRad rad)) rad [] [] [] [])⟩
      ⟨none,none,owners gridOut
        (GridGlobalTranspose.owners (iterate (initialState (GridGlobalTranspose.odRad rad)) (R*C*N)) rad D [] D' [])⟩ :=by
  intro hH axes ss es P cap raw marks L M rows G I D D' rad gridIn gridOut
  obtain ⟨n,hn,hs⟩:=GridSiteProjectionJoin.encoded_source rz g hR hN hC hb E incidence hinc F T U hU
  obtain ⟨m,hm,ht⟩:=GridGlobalTranspose.encoded_source (GridGlobalTranspose.markMatrix E G) hR hN hC V hV
  rw [GridGlobalTranspose.raw_table,GridGlobalTranspose.out_table] at ht
  rw [GridGlobalTranspose.out_table] at hm
  let a:GridSiteProjectionJoin.Cfg (d+2):=⟨some (.site (GridSiteLoop.start hH)),none,gridIn⟩
  let b:=GridGlobalTranspose.cfg GridGlobalTranspose.start none (initialState (GridGlobalTranspose.odRad rad)) rad D [] [] []
  let q:=GridGlobalTranspose.owners (iterate (initialState (GridGlobalTranspose.odRad rad)) (R*C*N)) rad D [] D' []
  have h:=joined hH a (.site (GridSiteLoop.start hH)) rfl gridOut n hs b rfl rfl rfl q rfl m ht
  have he:owners a.stk b.stk=owners gridIn (GridGlobalTranspose.owners (initialState (GridGlobalTranspose.odRad rad)) rad [] [] [] []):=by
    funext k
    cases k with
    | grid j=>rfl
    | perm j=>cases j with
      | read j=>cases j <;> rfl
      | hi j | rev | out=>rfl
  rw [he] at h
  change n≤GridSiteLoop.runPrice hH ss axes (chosen_pos rz g hR hN hb) es P U 0 cap+raw.length+marks.length+3+
      GridProjectedLoop.loopPrice rows+I.length+D.length+4 at hn
  change m≤GridGlobalTranspose.runPrice rad V 0 (R*C*N)+D'.length+2 at hm
  exact ⟨n+m+1,by omega,h⟩
end SharpSparseBases.Algorithm.Binary.GridFinalProjection
