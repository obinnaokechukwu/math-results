module
public import SharpSparseBases.AlgorithmMachineGridProjectedLoopSource
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSiteProjectionJoin
open Turing ConditionalTM2 CountedStackCompiler StackLinker LocalOdometer
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
inductive Bank (H:ℕ)| site (k:GridSiteLoop.Bank H)| projection (k:GridProjectedLoop.Bank)
deriving DecidableEq,Fintype
inductive Phase (H:ℕ)| site (p:GridSiteLoop.Phase H)| projection (p:GridProjectedLoop.Phase)| done
abbrev Alphabet {H:ℕ} (_:Bank H):=Bool
abbrev Reg:=Option Bool
abbrev Stmt (H:ℕ):=TM2.Stmt (Alphabet (H:=H)) (Phase H) Reg
abbrev Cfg (H:ℕ):=TM2.Cfg (Alphabet (H:=H)) (Phase H) Reg
def siteLayout {H:ℕ}:Layout (GridSiteLoop.Alphabet (H:=H)) (Alphabet (H:=H)):=⟨⟨Bank.site,fun _ _ h=>Bank.site.inj h⟩,fun _=>Equiv.refl Bool⟩
def projSlot {H:ℕ}:GridProjectedLoop.Bank→Bank H
 | .stage (.chunk true .source)=>.site .raw
 | .stage (.chunk false .source)=>.site .marks
 | k=>.projection k
def unProj {H:ℕ}:Bank H→GridProjectedLoop.Bank
 | .site .raw=>.stage (.chunk true .source)
 | .site .marks=>.stage (.chunk false .source)
 | .projection k=>k
 | _=>.outI
theorem unProj_left {H:ℕ}:Function.LeftInverse (unProj (H:=H)) projSlot:=by
  intro k
  cases k with
  | stage j=>
    cases j with
    | chunk side j=>cases side <;> cases j <;> rfl
    | project j | template j | work | revI | revM=>rfl
  | outI | outM=>rfl
def projLayout {H:ℕ}:Layout GridProjectedLoop.Alphabet (Alphabet (H:=H)):=⟨⟨projSlot,unProj_left.injective⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine {H:ℕ} (hH:0<H):Phase H→Stmt H
 | .site p=>relocate siteLayout Phase.site (fun _=>.projection .check) (GridSiteLoop.machine hH p)
 | .projection p=>relocate projLayout Phase.projection (fun _=>.done) (GridProjectedLoop.machine p)
 | .done=>.halt
def owners {H:ℕ} (s:GridSiteLoop.Bank H→List Bool) (p:GridProjectedLoop.Bank→List Bool):Bank H→List Bool
 | .site k=>s k | .projection (.stage (.chunk _ .source))=>[] | .projection k=>p k
def result {H:ℕ} (s:GridSiteLoop.Bank H→List Bool) (p:GridProjectedLoop.Bank→List Bool):Bank H→List Bool:=
  owners (Function.update (Function.update s .raw (p (.stage (.chunk true .source)))) .marks (p (.stage (.chunk false .source)))) p
theorem stack_calls {H:ℕ} (hH:0<H) (p:Phase H):stackCalls (machine hH p)≤5:=by
  cases p with
  | site p=>rw [machine,relocate_calls];exact Nat.le_trans (GridSiteLoop.stack_calls hH p) (by decide)
  | projection p=>rw [machine,relocate_calls];exact GridProjectedLoop.stack_calls p
  | done=>simp [machine,stackCalls]
theorem joined {H:ℕ} (hH:0<H) (a:GridSiteLoop.Cfg H) (p0:GridSiteLoop.Phase H)
    (ha:a.l=some p0) (z:GridSiteLoop.Bank H→List Bool) (n:ℕ)
    (hsite:Ticks (TM2.step (GridSiteLoop.machine hH)) n a ⟨none,none,z⟩)
    (b:GridProjectedLoop.Cfg) (hb:b.l=some .check) (hv:b.var=none)
    (hraw:b.stk (.stage (.chunk true .source))=z .raw)
    (hmarks:b.stk (.stage (.chunk false .source))=z .marks)
    (q:GridProjectedLoop.Bank→List Bool) (m:ℕ)
    (hproj:Ticks (TM2.step GridProjectedLoop.machine) m b ⟨none,none,q⟩):
    Ticks (TM2.step (machine hH)) (n+m+1)
      ⟨some (.site p0),a.var,owners a.stk b.stk⟩ ⟨none,none,result z q⟩ :=by
  have hr:Related siteLayout Phase.site (fun _=>.projection .check) a ⟨some (.site p0),a.var,owners a.stk b.stk⟩:=by
    refine ⟨by simp [Label,ha],rfl,?_⟩
    funext k;change (a.stk k).map id=_;rw [List.map_id]
  obtain ⟨s0,h0,hp,hf⟩:=halt_to_next siteLayout Phase.site (fun _=>.projection .check) (GridSiteLoop.machine hH) (machine hH) (fun _=>rfl) hsite hr
  have hs0:s0=owners z b.stk:=by
    funext k
    cases k with
    | site j=>have h:=congrFun hp j;change (s0 (.site j)).map id=_ at h;simpa [owners] using h
    | projection j=>
      rw [hf _ (by intro k;cases k <;> simp [siteLayout])]
      cases j with
      | stage j=>cases j with
        | chunk side j=>cases side <;> cases j <;> rfl
        | project j | template j | work | revI | revM=>rfl
      | outI | outM=>rfl
  subst s0
  have hr1:Related (projLayout (H:=H)) (@Phase.projection H) (fun _=>.done) b ⟨some (.projection .check),none,owners z b.stk⟩:=by
    refine ⟨by simp [Label,hb],hv.symm,?_⟩
    funext k
    change ((owners z b.stk) (projSlot k)).map id=_
    rw [List.map_id]
    cases k with
    | stage j=>
      cases j with
      | chunk side j=>cases side <;> cases j <;> first | rfl | exact hraw.symm | exact hmarks.symm
      | project j | template j | work | revI | revM=>rfl
    | outI | outM=>rfl
  obtain ⟨s1,h1,hp1,hf1⟩:=halt_to_next projLayout Phase.projection (fun _=>.done) GridProjectedLoop.machine (machine hH) (fun _=>rfl) hproj hr1
  have hp' (k:GridProjectedLoop.Bank):s1 (projSlot k)=q k:=by
    have h:=congrFun hp1 k;change (s1 (projSlot k)).map id=_ at h;simpa using h
  have hs1:s1=result z q:=by
    funext k
    by_cases hk:∃j,k=projSlot j
    · obtain ⟨j,rfl⟩:=hk
      rw [hp']
      cases j with
      | stage j=>
        cases j with
        | chunk side j=>cases side <;> cases j <;> rfl
        | project j | template j | work | revI | revM=>rfl
      | outI | outM=>rfl
    · rw [hf1 _ (by intro j h;exact hk ⟨j,h⟩)]
      cases k with
      | site j=>cases j with
        | raw=>exact False.elim (hk ⟨.stage (.chunk true .source),rfl⟩)
        | marks=>exact False.elim (hk ⟨.stage (.chunk false .source),rfl⟩)
        | core j | hi j=>rfl
      | projection j=>cases j with
        | stage j=>cases j with
          | chunk side j=>
            cases side <;> cases j
            all_goals first
              | rfl
              | exact False.elim (hk ⟨.stage (.chunk false .count),rfl⟩)
              | exact False.elim (hk ⟨.stage (.chunk true .count),rfl⟩)
              | exact False.elim (hk ⟨.stage (.chunk false .used),rfl⟩)
              | exact False.elim (hk ⟨.stage (.chunk true .used),rfl⟩)
              | exact False.elim (hk ⟨.stage (.chunk false .rev),rfl⟩)
              | exact False.elim (hk ⟨.stage (.chunk true .rev),rfl⟩)
              | exact False.elim (hk ⟨.stage (.chunk false .out),rfl⟩)
              | exact False.elim (hk ⟨.stage (.chunk true .out),rfl⟩)
          | project j=>exact False.elim (hk ⟨.stage (.project j),rfl⟩)
          | template j=>exact False.elim (hk ⟨.stage (.template j),rfl⟩)
          | work=>exact False.elim (hk ⟨.stage .work,rfl⟩)
          | revI=>exact False.elim (hk ⟨.stage .revI,rfl⟩)
          | revM=>exact False.elim (hk ⟨.stage .revM,rfl⟩)
        | outI=>exact False.elim (hk ⟨.outI,rfl⟩)
        | outM=>exact False.elim (hk ⟨.outM,rfl⟩)
  subst s1
  have h2:TM2.step (machine hH) ⟨some .done,none,result z q⟩=some ⟨none,none,result z q⟩:=rfl
  exact ticks_join (ticks_join h0 h1) (ticks_one h2)
variable {d R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_source (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b)
    (hR:0<R) (hN:0<N) (hC:0<C) (hb:∀i,0<b i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀m p,p∈incidence m↔p∈E m) (F:Finset (GridCell (Fin R) (Fin N) Z)) (T U:ℕ)
    (hU:∀i,GridSiteLoop.radices (chosen rz g (R:=R) (N:=N)) i≤U):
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
    ∃ n≤GridSiteLoop.runPrice hH ss axes (chosen_pos rz g hR hN hb) es P U 0 cap+raw.length+marks.length+3+
      GridProjectedLoop.loopPrice rows+I.length+D.length+4,
      Ticks (TM2.step (machine hH)) n
      ⟨some (.site (GridSiteLoop.start hH)),none,owners
        (GridSiteLoop.owners hH (initialState (GridSiteLoop.radices axes)) ss axes es P [] [] [] [])
        (GridProjectedLoop.owners (GridProjectedStage.owners N C T L M [] [] [] []) [] [])⟩
      ⟨none,none,result
        (GridSiteLoop.owners hH (iterate (initialState (GridSiteLoop.radices axes)) cap) ss axes es P [] [] raw marks)
        (GridProjectedLoop.owners (GridProjectedStage.owners N C T L M [] [] [] []) I D)⟩ :=by
  intro hH axes ss es P cap raw marks L M rows G I D
  obtain ⟨n,hn,hs⟩:=GridChosenSource.encoded_source_grid rz g hR hN hb E incidence hinc F U hU
  obtain ⟨m,hm,hp⟩:=GridProjectedLoop.encoded_source F g E T hN hC hb
  let a:=GridSiteLoop.cfg hH (GridSiteLoop.start hH) none (initialState (GridSiteLoop.radices axes)) ss axes es P [] [] [] []
  let z:=GridSiteLoop.owners hH (iterate (initialState (GridSiteLoop.radices axes)) cap) ss axes es P [] [] raw marks
  let b:=GridProjectedLoop.cfg (some .check) none (GridProjectedStage.owners N C T L M raw marks [] []) [] []
  let q:=GridProjectedLoop.owners (GridProjectedStage.owners N C T L M [] [] [] []) I D
  have h:=joined hH a (GridSiteLoop.start hH) rfl z n hs b rfl rfl rfl rfl q m hp
  have he:owners a.stk b.stk=owners a.stk (GridProjectedLoop.owners (GridProjectedStage.owners N C T L M [] [] [] []) [] []):=by
    funext k
    cases k with
    | site j=>rfl
    | projection j=>cases j with
      | stage j=>cases j with
        | chunk side k=>cases side <;> cases k <;> rfl
        | project j | template j | work | revI | revM=>rfl
      | outI | outM=>rfl
  rw [he] at h
  change n≤GridSiteLoop.runPrice hH ss axes (chosen_pos rz g hR hN hb) es P U 0 cap+raw.length+marks.length+3 at hn
  change m≤GridProjectedLoop.loopPrice rows+I.length+D.length+3 at hm
  exact ⟨n+m+1,by omega,h⟩
end SharpSparseBases.Algorithm.Binary.GridSiteProjectionJoin
