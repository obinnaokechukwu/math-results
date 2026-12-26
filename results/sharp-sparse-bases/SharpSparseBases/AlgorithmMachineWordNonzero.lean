module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
import Mathlib.Tactic

/-! Physical nonzero test of a fixed-width magnitude. Every bit is
read and restored; the OR is retained in finite control, never a
supplied sign/zero oracle. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WordNonzero
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | word | saved deriving DecidableEq,Repr,Fintype
inductive Phase | scan (seen:Bool) | restore (seen:Bool) | done (seen:Bool) deriving DecidableEq,Repr,Fintype,Inhabited
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def machine:Phase→Stmt
  | .scan h=>.pop .word (fun _ x=>x) (.branch Option.isSome
      (.push .saved (fun x=>x.getD false) (.goto fun x=>.scan (h||x.getD false))) (.goto fun _=>.restore h))
  | .restore h=>.pop .saved (fun _ x=>x) (.branch Option.isSome
      (.push .word (fun x=>x.getD false) (.goto fun _=>.restore h)) (.goto fun _=>.done h))
  | .done h=>.load (fun _=>some h) .halt
def owners (word saved:List Bool):Bank→List Bool | .word=>word | .saved=>saved
def cfg (p:Option Phase) (r:Register) (word saved:List Bool):Cfg:=⟨p,r,owners word saved⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by cases p <;> decide +revert
set_option linter.unusedSimpArgs false in
theorem scan_run (word saved:List Bool) (h:Bool) (r:Register):
    Ticks (TM2.step machine) (word.length+1) (cfg (some (.scan h)) r word saved)
      (cfg (some (.restore (h||word.any id))) none [] (word.reverse++saved)) :=by
  induction word generalizing saved h r with
  | nil=>
    apply ticks_one
    simp [machine,TM2.step,TM2.stepAux,cfg,owners]
  | cons x xs ih=>
    have he:TM2.step machine (cfg (some (.scan h)) r (x::xs) saved)=
      some (cfg (some (.scan (h||x))) (some x) xs (x::saved)):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
      funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Bool.or_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons he (ih (x::saved) (h||x) (some x))
set_option linter.unusedSimpArgs false in
theorem restore_run (word saved:List Bool) (h:Bool) (r:Register):
    Ticks (TM2.step machine) (saved.length+2) (cfg (some (.restore h)) r word saved)
      (cfg none (some h) (saved.reverse++word) []) :=by
  induction saved generalizing word r with
  | nil=>
    have he:TM2.step machine (cfg (some (.restore h)) r word [])=some (cfg (some (.done h)) none word []):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners]
    exact Ticks.cons he (ticks_one (by rfl))
  | cons x xs ih=>
    have he:TM2.step machine (cfg (some (.restore h)) r word (x::xs))=
      some (cfg (some (.restore h)) (some x) (x::word) xs):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
      funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons he (ih (x::word) (some x))
theorem encoded (word:List Bool) (r:Register):
    Ticks (TM2.step machine) (2*word.length+3) (cfg (some (.scan false)) r word [])
      (cfg none (some (word.any id)) word []) :=by
  have h₁:=scan_run word [] false r
  simp only [Bool.false_or,List.append_nil] at h₁
  have h₂:=restore_run [] word.reverse (word.any id) none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h₂
  have h:=ticks_join h₁ h₂
  convert h using 1;omega
end SharpSparseBases.Algorithm.Binary.WordNonzero
