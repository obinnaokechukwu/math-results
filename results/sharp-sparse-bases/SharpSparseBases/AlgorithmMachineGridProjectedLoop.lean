module
public import SharpSparseBases.AlgorithmMachineGridProjectedStage
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridProjectedLoop
open Turing ConditionalTM2 CountedStackCompiler StackLinker
open GridProjectedStage hiding Bank Phase Alphabet Stmt Cfg machine cfg owners start
inductive Bank | stage (k:GridProjectedStage.Bank) | outI | outM deriving DecidableEq,Fintype
inductive Phase | check | stage (p:GridProjectedStage.Phase) | reverseI | reverseM | done
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def layout:Layout GridProjectedStage.Alphabet Alphabet:=⟨⟨Bank.stage,fun _ _ h=>Bank.stage.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine :Phase→Stmt
 | .check=>.peek (.stage (.chunk true .source)) (fun _ x=>x) (.branch Option.isSome (.goto fun _=>.stage GridProjectedStage.start) (.goto fun _=>.reverseI))
 | .stage p=>relocate layout Phase.stage (fun _=>.check) (GridProjectedStage.machine p)
 | .reverseI=>.pop (.stage .revI) (fun _ x=>x) (.branch Option.isSome (.push .outI (fun x=>x.getD false) (.goto fun _=>.reverseI)) (.goto fun _=>.reverseM))
 | .reverseM=>.pop (.stage .revM) (fun _ x=>x) (.branch Option.isSome (.push .outM (fun x=>x.getD false) (.goto fun _=>.reverseM)) (.goto fun _=>.done))
 | .done=>.halt
def owners (s:GridProjectedStage.Bank→List Bool) (oi om:List Bool):Bank→List Bool
 | .stage k=>s k | .outI=>oi | .outM=>om
def cfg (q:Option Phase) (v:Reg) (s:GridProjectedStage.Bank→List Bool) (oi om:List Bool):Cfg:=⟨q,v,owners s oi om⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | stage p=>rw [machine,relocate_calls];exact GridProjectedStage.stack_calls p
  | check | reverseI | reverseM | done=>decide
structure Row (N C T:ℕ) where
  raw:List (List Bool)
  blocks:List (List (Bool×List Bool))
  hraw:∀r∈raw,r.length=N
  hne:raw≠[]
  hblocks:∀xs∈blocks,xs.length=N
  hbne:blocks≠[]
  hmarks:∀xs∈blocks,∀z∈xs,z.2.length=C
  he:(GridProjectedRow.iBlocks blocks).flatten=GridTrimMask.mask T (GridRetainMask.retainBlocks (GridRetainMask.tokens N) raw)
def Row.rawWire {N C T:ℕ} (r:Row N C T):List Bool:=r.raw.flatten
def Row.markWire {N C T:ℕ} (r:Row N C T):List Bool:=GridProjectedRow.rawMarkWire r.blocks
def Row.I {N C T:ℕ} (r:Row N C T):List Bool:=GridFoldOr.finalSeen (GridFoldOr.tokens N) (GridProjectedRow.iBlocks r.blocks)
def Row.M {N C T:ℕ} (r:Row N C T):List Bool:=GridFoldOr.finalSeen (GridFoldOr.tokens (N*C)) (GridProjectedRow.mBlocks r.blocks)
def rawAll {N C T:ℕ} (rs:List (Row N C T)):List Bool:=rs.flatMap Row.rawWire
def markAll {N C T:ℕ} (rs:List (Row N C T)):List Bool:=rs.flatMap Row.markWire
def iAll {N C T:ℕ} (rs:List (Row N C T)):List Bool:=rs.flatMap Row.I
def mAll {N C T:ℕ} (rs:List (Row N C T)):List Bool:=rs.flatMap Row.M
def loopPrice {N C T:ℕ}:List (Row N C T)→ℕ
 | []=>1 | r::rs=>GridProjectedStage.stagePrice N C T r.raw r.blocks+1+loopPrice rs
theorem raw_ne {N C T:ℕ} (hN:0<N) (r:Row N C T):r.rawWire≠[]:=by
  obtain ⟨a,as,ha⟩:=List.exists_cons_of_ne_nil r.hne
  have h:=r.hraw a (by simp [ha])
  intro hh
  simp [Row.rawWire,ha] at hh
  rw [hh.1] at h
  simp at h;omega
theorem loop {N C T:ℕ} (hN:0<N) (hC:0<C) (rows:List (Row N C T)) (L M:ℕ)
    (hL:∀r∈rows,r.rawWire.length=L) (hM:∀r∈rows,r.markWire.length=M)
    (ri rm oi om:List Bool) (v:Reg):
    ∃ n≤loopPrice rows,Ticks (TM2.step machine) n
      (cfg (some .check) v (GridProjectedStage.owners N C T L M (rawAll rows) (markAll rows) ri rm) oi om)
      (cfg (some .reverseI) none (GridProjectedStage.owners N C T L M [] [] ((iAll rows).reverse++ri) ((mAll rows).reverse++rm)) oi om) :=by
  induction rows generalizing ri rm v with
  | nil=>exact ⟨1,by simp [loopPrice],ticks_one rfl⟩
  | cons r rs ih=>
    have hrL:=hL r (by simp)
    have hrM:=hM r (by simp)
    obtain ⟨a,as,ha⟩:=List.exists_cons_of_ne_nil (raw_ne hN r)
    let s:=GridProjectedStage.owners N C T L M (rawAll (r::rs)) (markAll (r::rs)) ri rm
    have hcheck:TM2.step machine (cfg (some .check) v s oi om)=some (cfg (some (.stage GridProjectedStage.start)) (some a) s oi om):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,s,GridProjectedStage.owners,rawAll,ha]
    obtain ⟨n,hn,hstage⟩:=GridProjectedStage.encoded N C T hN hC r.raw r.blocks r.hraw r.hne r.hblocks r.hbne r.hmarks r.he (rawAll rs) (markAll rs) ri rm (some a)
    have hrel:Related layout Phase.stage (fun _=>.check)
      (GridProjectedStage.cfg (some GridProjectedStage.start) (some a)
        (GridProjectedStage.owners N C T r.rawWire.length r.markWire.length (r.rawWire++rawAll rs) (r.markWire++markAll rs) ri rm))
      (cfg (some (.stage GridProjectedStage.start)) (some a) s oi om):=by
      refine ⟨rfl,rfl,?_⟩
      funext k
      change (s k).map id=_
      rw [List.map_id]
      simp only [s,rawAll,markAll,List.flatMap_cons,←hrL,←hrM,Row.rawWire,Row.markWire];rfl
    obtain ⟨s0,h0,hp,hf⟩:=halt_to_next layout Phase.stage (fun _=>.check) GridProjectedStage.machine machine (fun _=>rfl) hstage hrel
    have he:s0=owners (GridProjectedStage.owners N C T L M (rawAll rs) (markAll rs) (r.I.reverse++ri) (r.M.reverse++rm)) oi om:=by
      funext k
      cases k with
      | stage j=>
        have h:=congrFun hp j
        change (s0 (.stage j)).map id=_ at h
        rw [List.map_id] at h
        simpa [Row.I,Row.M,←hrL,←hrM,Row.rawWire,Row.markWire,owners] using h
      | outI | outM=>rw [hf _ (by intro j;cases j <;> simp [layout])];rfl
    subst s0
    obtain ⟨k,hk,hrun⟩:=ih (fun q h=>hL q (by simp [h])) (fun q h=>hM q (by simp [h])) (r.I.reverse++ri) (r.M.reverse++rm) none
    refine ⟨1+n+k,?_,?_⟩
    · simp only [loopPrice];omega
    · simpa [iAll,mAll,List.reverse_append,List.append_assoc] using ticks_join (ticks_join (ticks_one hcheck) h0) hrun
set_option linter.unusedSimpArgs false in
theorem reverseI_run (N C T L M:ℕ) (ri rm oi om:List Bool) (v:Reg):
    Ticks (TM2.step machine) (ri.length+1)
      (cfg (some .reverseI) v (GridProjectedStage.owners N C T L M [] [] ri rm) oi om)
      (cfg (some .reverseM) none (GridProjectedStage.owners N C T L M [] [] [] rm) (ri.reverse++oi) om):=by
  induction ri generalizing oi v with
  | nil=>exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,owners,GridProjectedStage.owners])
  | cons a xs ih=>
    have h:TM2.step machine (cfg (some .reverseI) v (GridProjectedStage.owners N C T L M [] [] (a::xs) rm) oi om)=some (cfg (some .reverseI) (some a) (GridProjectedStage.owners N C T L M [] [] xs rm) (a::oi) om):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,GridProjectedStage.owners,Function.update]
      funext k;cases k with
      | stage j=>
        cases j <;> simp [Function.update,owners,GridProjectedStage.owners]
        rename_i side k;cases k <;> rfl
      | outI | outM=>rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one h) (ih (a::oi) (some a))
set_option linter.unusedSimpArgs false in
theorem reverseM_run (N C T L M:ℕ) (rm oi om:List Bool) (v:Reg):
    Ticks (TM2.step machine) (rm.length+1)
      (cfg (some .reverseM) v (GridProjectedStage.owners N C T L M [] [] [] rm) oi om)
      (cfg (some .done) none (GridProjectedStage.owners N C T L M [] [] [] []) oi (rm.reverse++om)):=by
  induction rm generalizing om v with
  | nil=>exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,owners,GridProjectedStage.owners])
  | cons a xs ih=>
    have h:TM2.step machine (cfg (some .reverseM) v (GridProjectedStage.owners N C T L M [] [] [] (a::xs)) oi om)=some (cfg (some .reverseM) (some a) (GridProjectedStage.owners N C T L M [] [] [] xs) oi (a::om)):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,GridProjectedStage.owners,Function.update]
      funext k;cases k with
      | stage j=>
        cases j <;> simp [Function.update,owners,GridProjectedStage.owners]
        rename_i side k;cases k <;> rfl
      | outI | outM=>rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one h) (ih (a::om) (some a))
theorem encoded {N C T:ℕ} (hN:0<N) (hC:0<C) (rows:List (Row N C T)) (L M:ℕ)
    (hL:∀r∈rows,r.rawWire.length=L) (hM:∀r∈rows,r.markWire.length=M):
    ∃ n≤loopPrice rows+(iAll rows).length+(mAll rows).length+3,Ticks (TM2.step machine) n
      (cfg (some .check) none (GridProjectedStage.owners N C T L M (rawAll rows) (markAll rows) [] []) [] [])
      (cfg none none (GridProjectedStage.owners N C T L M [] [] [] []) (iAll rows) (mAll rows)):=by
  obtain ⟨n,hn,h⟩:=loop hN hC rows L M hL hM [] [] [] [] none
  simp only [List.append_nil] at h
  have hI:=reverseI_run N C T L M (iAll rows).reverse (mAll rows).reverse [] [] none
  have hM:=reverseM_run N C T L M (mAll rows).reverse (iAll rows) [] none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at hI hM
  have hlast:TM2.step machine (cfg (some .done) none (GridProjectedStage.owners N C T L M [] [] [] []) (iAll rows) (mAll rows))=some (cfg none none (GridProjectedStage.owners N C T L M [] [] [] []) (iAll rows) (mAll rows)):=rfl
  exact ⟨_,by omega,ticks_join (ticks_join (ticks_join h hI) hM) (ticks_one hlast)⟩
end SharpSparseBases.Algorithm.Binary.GridProjectedLoop
