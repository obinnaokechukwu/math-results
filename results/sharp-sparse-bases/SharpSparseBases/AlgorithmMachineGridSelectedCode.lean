module
public import SharpSparseBases.AlgorithmMachineGridSupportFixSource
public import SharpSparseBases.AlgorithmMachineCompactCopy
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSelectedCode
open Turing ConditionalTM2 StackLinker
abbrev tok:=RowLookup.tokens
inductive Bank | size | rank | work | out deriving DecidableEq,Fintype,Repr
inductive Phase | first | second | restore (many:Bool) | copy (q:CompactCopy.Phase) | add | done
deriving DecidableEq,Fintype,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def slot:CompactCopy.Bank→Bank
  | .source=>.rank | .work=>.work | .out=>.out
def layout:Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨slot,by intro i j h;cases i <;> cases j <;> simp_all [slot]⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .first=>.pop .size (fun _ x=>x) (.goto fun _=>.second)
  | .second=>.peek .size (fun _ x=>x) (.goto fun r=>.restore r.isSome)
  | .restore b=>.push .size (fun _=>false) (.goto fun _=>if b then .copy .take else .done)
  | .copy q=>relocate layout .copy (fun _=>.add) (CompactCopy.machine q)
  | .add=>.push .out (fun _=>false) (.goto fun _=>.done)
  | .done=>.halt
def owners (n j c:ℕ):Bank→List Bool
  | .size=>tok n | .rank=>tok j | .out=>tok c | .work=>[]
def cfg (p:Option Phase) (r:Reg) (n j c:ℕ):Cfg:=⟨p,r,owners n j c⟩
theorem copy_run (n j:ℕ) (r:Reg):
    Ticks (TM2.step machine) (2*j+3) (cfg (some (.copy .take)) r n j 0)
      (cfg (some .add) none n j j):=by
  have hc:=CompactCopy.encoded_copy (tok j) [] r
  simp only [RowLookup.tokens,List.length_replicate,List.append_nil] at hc
  have hb:Related layout .copy (fun _=>.add) (CompactCopy.cfg .take r (tok j) [] [])
      (cfg (some (.copy .take)) r n j 0):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,layout,slot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,tok,RowLookup.tokens]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run layout .copy (fun _=>.add) CompactCopy.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some .add) none n j j:=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hproj⟩:=hr
    change p=some .add at hp
    change v=none at hv
    subst p;subst v;congr 1;funext k
    have H (i:CompactCopy.Bank):st (slot i)=CompactCopy.owners (tok j) [] (tok j) i:=by
      have hh:=congrFun hproj i;simp [project,layout] at hh;exact hh
    cases k with
    | size=>exact hf _ (by intro i;cases i <;> simp [layout,slot])
    | rank=>exact H .source
    | work=>exact H .work
    | out=>exact H .out
  exact he ▸ hz

theorem encoded (n j:ℕ) (r:Reg) (hn:0<n):
    ∃ t≤2*j+8,Ticks (TM2.step machine) t (cfg (some .first) r n j 0)
      (cfg none none n j (if n=1 then 0 else j+1)):=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h₁:TM2.step machine (cfg (some .first) r (n+1) j 0)=some (cfg (some .second) (some false) n j 0):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,RowLookup.tokens,List.replicate_succ]
    funext k;cases k <;> rfl
  cases n with
  | zero=>
    have h₂:TM2.step machine (cfg (some .second) (some false) 0 j 0)=some (cfg (some (.restore false)) none 0 j 0):=rfl
    have h₃:TM2.step machine (cfg (some (.restore false)) none 0 j 0)=some (cfg (some .done) none 1 j 0):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,RowLookup.tokens]
      funext k;cases k <;> rfl
    have h₄:TM2.step machine (cfg (some .done) none 1 j 0)=some (cfg none none 1 j 0):=rfl
    exact ⟨4,by omega,by simpa using ticks_join (ticks_join (ticks_join (ticks_one h₁) (ticks_one h₂)) (ticks_one h₃)) (ticks_one h₄)⟩
  | succ n=>
    have h₂:TM2.step machine (cfg (some .second) (some false) (n+1) j 0)=some (cfg (some (.restore true)) (some false) (n+1) j 0):=rfl
    have h₃:TM2.step machine (cfg (some (.restore true)) (some false) (n+1) j 0)=some (cfg (some (.copy .take)) (some false) (n+2) j 0):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,RowLookup.tokens,List.replicate_succ]
      funext k;cases k <;> rfl
    have h₄:=copy_run (n+2) j (some false)
    have h₅:TM2.step machine (cfg (some .add) none (n+2) j j)=some (cfg (some .done) none (n+2) j (j+1)):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,RowLookup.tokens]
      funext k;cases k <;> rfl
    have h₆:TM2.step machine (cfg (some .done) none (n+2) j (j+1))=some (cfg none none (n+2) j (j+1)):=rfl
    exact ⟨1+1+1+(2*j+3)+1+1,by omega,by simpa using ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_one h₁) (ticks_one h₂)) (ticks_one h₃)) h₄) (ticks_one h₅)) (ticks_one h₆)⟩

end SharpSparseBases.Algorithm.Binary.GridSelectedCode
