module
public import SharpSparseBases.AlgorithmMachineGridSupportLookup
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSupportFullInit
open Turing ConditionalTM2 CountedStackCompiler
abbrev tok:=RowLookup.tokens
inductive Bank | count | saved | out deriving DecidableEq,Fintype,Repr
inductive Phase | start | scan | restore | done deriving DecidableEq,Fintype,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def machine:Phase→Stmt
  | .start=>.push .out (fun _=>false) (.goto fun _=>.scan)
  | .scan=>.pop .count (fun _ x=>x)
      (.branch Option.isSome
        (.push .saved (fun _=>false) (.push .out (fun _=>true)
          (.push .out (fun _=>true) (.goto fun _=>.scan))))
        (.goto fun _=>.restore))
  | .restore=>.pop .saved (fun _ x=>x)
      (.branch Option.isSome (.push .count (fun _=>false) (.goto fun _=>.restore)) (.goto fun _=>.done))
  | .done=>.halt
def owners (count saved out:List Bool):Bank→List Bool
  | .count=>count | .saved=>saved | .out=>out
def cfg (q:Option Phase) (r:Reg) (count saved out:List Bool):Cfg:=⟨q,r,owners count saved out⟩
theorem scan_run (n:ℕ) (saved out:List Bool) (r:Reg):
    Ticks (TM2.step machine) (n+1)
      (cfg (some .scan) r (tok n) saved out)
      (cfg (some .restore) none [] (tok n++saved) (List.replicate (2*n) true++out)):=by
  induction n generalizing saved out r with
  | zero=>
    apply ticks_one
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,RowLookup.tokens]
  | succ n ih=>
    have h:TM2.step machine (cfg (some .scan) r (tok (n+1)) saved out)=
        some (cfg (some .scan) (some false) (tok n) (false::saved) (true::true::out)):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,RowLookup.tokens,List.replicate_succ]
      funext k;cases k <;> rfl
    have h₁:=Ticks.cons h (ih (false::saved) (true::true::out) (some false))
    simpa [RowLookup.tokens,List.replicate_succ',List.append_assoc,Nat.mul_succ] using h₁
theorem restore_run (n:ℕ) (count out:List Bool) (r:Reg):
    Ticks (TM2.step machine) (n+1)
      (cfg (some .restore) r count (tok n) out)
      (cfg (some .done) none (tok n++count) [] out):=by
  induction n generalizing count r with
  | zero=>
    apply ticks_one
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,RowLookup.tokens]
  | succ n ih=>
    have h:TM2.step machine (cfg (some .restore) r count (tok (n+1)) out)=
        some (cfg (some .restore) (some false) (false::count) (tok n) out):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,RowLookup.tokens,List.replicate_succ]
      funext k;cases k <;> rfl
    simpa [RowLookup.tokens,List.replicate_succ',List.append_assoc] using Ticks.cons h (ih (false::count) (some false))
theorem wire_full (n:ℕ):
    UnaryRecordLookup.wire (List.replicate n 0)=List.replicate (2*n) true++[false]:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    unfold UnaryRecordLookup.wire at ih ⊢
    simp only [List.replicate_succ,List.flatMap_cons,List.append_assoc]
    rw [ih]
    simp [Recount.addrWire,Nat.mul_succ,List.replicate_succ]
theorem encoded (n:ℕ) (r:Reg):
    Ticks (TM2.step machine) (2*n+4) (cfg (some .start) r (tok n) [] [])
      (cfg none none (tok n) [] (UnaryRecordLookup.wire (List.replicate n 0))):=by
  have h₁:TM2.step machine (cfg (some .start) r (tok n) [] [])=some (cfg (some .scan) r (tok n) [] [false]) :=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners]
    funext k;cases k <;> rfl
  have h₂:=scan_run n [] [false] r
  have h₃:=restore_run n [] (List.replicate (2*n) true++[false]) none
  simp only [List.append_nil] at h₂ h₃
  have h₄:TM2.step machine (cfg (some .done) none (tok n) [] (List.replicate (2*n) true++[false]))=
      some (cfg none none (tok n) [] (List.replicate (2*n) true++[false])):=rfl
  rw [wire_full]
  convert ticks_join (ticks_join (ticks_join (ticks_one h₁) h₂) h₃) (ticks_one h₄) using 1
  omega

open GridJobs GridSupportLookup
universe u
variable {d:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type u} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem supportCodes_full (S:GridSupports Z b) (base:SupportAssignment S) (h:∀s,S s=Finset.univ)
    (alphabet:∀i,Z i≃Fin (sizes i)) (i:Fin d):
    GridSupportLookup.supportCodes S alphabet base i=List.replicate (b i) 0:=by
  simp [GridSupportLookup.supportCodes,GridJobs.fixedFor,h,GridSupportLookup.code,List.ofFn_const]

end SharpSparseBases.Algorithm.Binary.GridSupportFullInit
