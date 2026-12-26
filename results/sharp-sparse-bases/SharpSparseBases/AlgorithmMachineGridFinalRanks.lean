module
public import SharpSparseBases.AlgorithmMachineGridSupportLookup
public import SharpSparseBases.AlgorithmMachineReverseMove
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridFinalRanks
open Turing ConditionalTM2 StackLinker
inductive Bank | source | rev | out deriving DecidableEq,Fintype,Repr
inductive Phase | header | firstBody | body | reverse (q:ReverseMove.Phase) | done | error
deriving DecidableEq,Fintype,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def slot:ReverseMove.Bank→Bank
  | .word=>.rev | .out=>.out
def layout:Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨slot,by intro i j h;cases i <;> cases j <;> simp_all [slot]⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .header=>.pop .source (fun _ x=>x)
      (.branch Option.isSome (.push .rev (fun r=>r.getD false)
          (.goto fun r=>if r.getD false then .firstBody else .reverse .move)) (.goto fun _=>.error))
  | .firstBody=>.pop .source (fun _ x=>x)
      (.branch Option.isSome
        (.branch (fun r=>r.getD false) (.push .rev (fun _=>true) (.goto fun _=>.header)) (.goto fun _=>.body))
        (.goto fun _=>.error))
  | .body=>.pop .source (fun _ x=>x)
      (.branch Option.isSome (.push .rev (fun r=>r.getD false)
        (.goto fun r=>if r.getD false then .header else .body)) (.goto fun _=>.error))
  | .reverse q=>relocate layout .reverse (fun _=>.done) (ReverseMove.machine q)
  | .done | .error=>.halt
def owners (src rev out:List Bool):Bank→List Bool
  | .source=>src | .rev=>rev | .out=>out
def cfg (p:Option Phase) (r:Reg) (src rev out:List Bool):Cfg:=⟨p,r,owners src rev out⟩
abbrev tok:=RowLookup.tokens
theorem body_run (n:ℕ) (tail rev:List Bool) (r:Reg):
    Ticks (TM2.step machine) (n+1)
      (cfg (some .body) r (tok n++true::tail) rev [])
      (cfg (some .header) (some true) tail (true::(tok n++rev)) []):=by
  induction n generalizing rev r with
  | zero=>
    apply ticks_one
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,RowLookup.tokens]
    funext k;cases k <;> rfl
  | succ n ih=>
    have h:TM2.step machine (cfg (some .body) r (tok (n+1)++true::tail) rev [])=
      some (cfg (some .body) (some false) (tok n++true::tail) (false::rev) []):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,RowLookup.tokens,List.replicate_succ]
      funext k;cases k <;> rfl
    simpa [RowLookup.tokens,List.replicate_succ',List.append_assoc] using Ticks.cons h (ih (false::rev) (some false))

theorem record_run (n:ℕ) (tail rev:List Bool) (r:Reg):
    Ticks (TM2.step machine) (if n=0 then 2 else n+2)
      (cfg (some .header) r (Recount.addrWire n++tail) rev [])
      (cfg (some .header) (some true) tail ((Recount.addrWire (n-1)).reverse++rev) []):=by
  have h₁:TM2.step machine (cfg (some .header) r (Recount.addrWire n++tail) rev [])=
      some (cfg (some .firstBody) (some true) (tok n++true::tail) (true::rev) []):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,Recount.addrWire,tok,RowLookup.tokens,List.append_assoc]
    funext k;cases k <;> rfl
  cases n with
  | zero=>
    have h₂:TM2.step machine (cfg (some .firstBody) (some true) (tok 0++true::tail) (true::rev) [])=
        some (cfg (some .header) (some true) tail (true::true::rev) []):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,RowLookup.tokens]
      funext k;cases k <;> rfl
    simpa [Recount.addrWire,RowLookup.tokens] using ticks_join (ticks_one h₁) (ticks_one h₂)
  | succ n=>
    have h₂:TM2.step machine (cfg (some .firstBody) (some true) (tok (n+1)++true::tail) (true::rev) [])=
        some (cfg (some .body) (some false) (tok n++true::tail) (true::rev) []):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,RowLookup.tokens,List.replicate_succ]
      funext k;cases k <;> rfl
    have h₃:=body_run n tail (true::rev) (some false)
    convert ticks_join (ticks_join (ticks_one h₁) (ticks_one h₂)) h₃ using 1
    · simp;omega
    · simp [Recount.addrWire,RowLookup.tokens,List.reverse_append,List.append_assoc,List.reverse_replicate]
def scanPrice (ds:List ℕ):ℕ:=(ds.map fun n=>if n=0 then 2 else n+2).sum+1

theorem scan_run (ds:List ℕ) (rev:List Bool) (r:Reg):
    Ticks (TM2.step machine) (scanPrice ds)
      (cfg (some .header) r (UnaryRecordLookup.wire ds) rev [])
      (cfg (some (.reverse .move)) (some false) [] ((UnaryRecordLookup.wire (ds.map fun n=>n-1)).reverse++rev) []):=by
  induction ds generalizing rev r with
  | nil=>
    apply ticks_one
    simp [UnaryRecordLookup.wire,TM2.step,TM2.stepAux,machine,cfg,owners]
    funext k;cases k <;> rfl
  | cons n ds ih=>
    have h₁:=record_run n (UnaryRecordLookup.wire ds) rev r
    have h₂:=ih ((Recount.addrWire (n-1)).reverse++rev) (some true)
    have h:=ticks_join h₁ h₂
    simpa [scanPrice,UnaryRecordLookup.wire,List.flatMap_cons,List.map_cons,List.reverse_append,List.append_assoc,Nat.add_assoc] using h

theorem reverse_run (xs:List Bool):
    Ticks (TM2.step machine) (xs.length+2)
      (cfg (some (.reverse .move)) (some false) [] xs.reverse [])
      (cfg (some .done) none [] [] xs):=by
  have hc:=ReverseMove.encoded xs.reverse [] (some false)
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at hc
  have hb:Related layout .reverse (fun _=>.done) (ReverseMove.cfg (some .move) (some false) xs.reverse [])
      (cfg (some (.reverse .move)) (some false) [] xs.reverse []):=by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,layout,slot,cfg,owners,ReverseMove.cfg,ReverseMove.owners]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run layout .reverse (fun _=>.done) ReverseMove.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some .done) none [] [] xs:=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hproj⟩:=hr
    change p=some .done at hp
    change v=none at hv
    subst p;subst v;congr 1;funext k
    have H (k:ReverseMove.Bank):st (slot k)=ReverseMove.owners [] xs k:=by
      have hh:=congrFun hproj k;simp [project,layout,ReverseMove.cfg] at hh;exact hh
    cases k with
    | source=>exact hf _ (by intro i;cases i <;> simp [layout,slot])
    | rev=>exact H .word
    | out=>exact H .out
  exact he ▸ hz

theorem encoded (ds:List ℕ) (r:Reg):
    let out:=UnaryRecordLookup.wire (ds.map fun n=>n-1)
    Ticks (TM2.step machine) (scanPrice ds+out.length+3)
      (cfg (some .header) r (UnaryRecordLookup.wire ds) [] []) (cfg none none [] [] out):=by
  dsimp only
  let out:=UnaryRecordLookup.wire (ds.map fun n=>n-1)
  have h₁:=scan_run ds [] r
  simp only [List.append_nil] at h₁
  have h₂:=reverse_run out
  have h₃:TM2.step machine (cfg (some .done) none [] [] out)=some (cfg none none [] [] out):=rfl
  convert ticks_join (ticks_join h₁ h₂) (ticks_one h₃) using 1

end SharpSparseBases.Algorithm.Binary.GridFinalRanks
