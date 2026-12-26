module
public import SharpSparseBases.AlgorithmMachineStackLinker
import Mathlib.Tactic
/-! Preserving physical unary-length copy with chosen token bit. Every
source token is popped to saved and emits one uniform token; the original
word is then restored, with exact charged scan and restore. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UniformCopy
open Turing CountedStackCompiler ConditionalTM2
inductive Bank | source | saved | out deriving DecidableEq,Repr,Fintype
inductive Phase | scan | restore | done deriving DecidableEq,Repr,Fintype,Inhabited
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Reg:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def machine (b:Bool):Phase→Stmt
 | .scan=>.pop .source (fun _ x=>x) (.branch Option.isSome
      (.push .saved (fun x=>x.getD false) (.push .out (fun _=>b) (.goto fun _=>.scan))) (.goto fun _=>.restore))
 | .restore=>.pop .saved (fun _ x=>x) (.branch Option.isSome
      (.push .source (fun x=>x.getD false) (.goto fun _=>.restore)) (.goto fun _=>.done))
 | .done=>.load (fun _=>none) .halt
def owners (source saved out:List Bool):Bank→List Bool
 | .source=>source | .saved=>saved | .out=>out
def cfg (p:Option Phase) (r:Reg) (source saved out:List Bool):Cfg:=⟨p,r,owners source saved out⟩
theorem stack_calls (b:Bool) (p:Phase):stackCalls (machine b p)≤3:=by cases p <;> decide +revert
theorem scanRun (b:Bool) (source saved out:List Bool) (r:Reg):
    Ticks (TM2.step (machine b)) (source.length+1) (cfg (some .scan) r source saved out)
      (cfg (some .restore) none [] (source.reverse++saved) (List.replicate source.length b++out)):=by
  induction source generalizing saved out r with
  | nil=>apply ticks_one;simp [machine,TM2.step,TM2.stepAux,cfg,owners]
  | cons x xs ih=>
    have h:TM2.step (machine b) (cfg (some .scan) r (x::xs) saved out)=
      some (cfg (some .scan) (some x) xs (x::saved) (b::out)):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners];funext k;cases k <;> rfl
    have H:=ticks_join (ticks_one h) (ih (x::saved) (b::out) (some x))
    rw [show List.replicate xs.length b++b::out=List.replicate (x::xs).length b++out by rw [List.length_cons,List.replicate_succ',List.append_assoc];rfl] at H
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using H
theorem restoreRun (b:Bool) (source saved out:List Bool) (r:Reg):
    Ticks (TM2.step (machine b)) (saved.length+2) (cfg (some .restore) r source saved out)
      (cfg none none (saved.reverse++source) [] out):=by
  induction saved generalizing source r with
  | nil=>
    have H:TM2.step (machine b) (cfg (some .restore) r source [] out)=some (cfg (some .done) none source [] out):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners]
    simpa using ticks_join (ticks_one H) (ticks_one (show TM2.step (machine b) (cfg (some .done) none source [] out)=some (cfg none none source [] out) from rfl))
  | cons x xs ih=>
    have H:TM2.step (machine b) (cfg (some .restore) r source (x::xs) out)=some (cfg (some .restore) (some x) (x::source) xs out):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners];funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one H) (ih (x::source) (some x))
theorem encoded (b:Bool) (source out:List Bool):
    Ticks (TM2.step (machine b)) (2*source.length+3) (cfg (some .scan) none source [] out)
      (cfg none none source [] (List.replicate source.length b++out)):=by
  have hs:=scanRun b source [] out none
  simp only [List.append_nil] at hs
  have H:=ticks_join hs (restoreRun b [] source.reverse (List.replicate source.length b++out) none)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at H
  convert H using 1;omega
end SharpSparseBases.Algorithm.Binary.UniformCopy
