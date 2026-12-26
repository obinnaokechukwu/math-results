module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UnaryFalseMove
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | source | out deriving DecidableEq,Repr,Fintype
inductive Phase | next | done deriving DecidableEq,Repr,Fintype,Inhabited
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def machine:Phase→Stmt
 | .next=>.pop .source (fun _ x=>x) (.branch Option.isSome
      (.push .out (fun _=>false) (.goto fun _=>.next)) (.goto fun _=>.done))
 | .done=>.halt
def owners (s t:List Bool):Bank→List Bool | .source=>s | .out=>t
def cfg (p:Option Phase) (r:Register) (s t:List Bool):Cfg:=⟨p,r,owners s t⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by cases p <;> decide
theorem encoded (s t:List Bool) (r:Register):
    Ticks (TM2.step machine) (s.length+2) (cfg (some .next) r s t)
      (cfg none none [] (List.replicate s.length false++t)):=by
  induction s generalizing t r with
  | nil=>
    have h:TM2.step machine (cfg (some .next) r [] t)=some (cfg (some .done) none [] t):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners]
    have h':Ticks (TM2.step machine) 2 (cfg (some .next) r [] t) (cfg none none [] t):=
      ticks_join (ticks_one h) (ticks_one (by rfl))
    exact h'
  | cons x xs ih=>
    have h:TM2.step machine (cfg (some .next) r (x::xs) t)=some (cfg (some .next) (some x) xs (false::t)):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners];funext b;cases b <;> rfl
    have e:=ticks_join (ticks_one h) (ih (false::t) (some x))
    rw [show List.replicate xs.length false++false::t=List.replicate (x::xs).length false++t by rw [List.length_cons,List.replicate_succ',List.append_assoc];rfl] at e
    convert e using 1;simp only [List.length_cons];omega
end SharpSparseBases.Algorithm.Binary.UnaryFalseMove
