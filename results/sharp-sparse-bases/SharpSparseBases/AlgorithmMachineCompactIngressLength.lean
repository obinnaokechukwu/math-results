module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactIngressLength
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | input | reverse | count deriving DecidableEq,Repr,Fintype
inductive Phase | scan | restore | done deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Reg:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def go (q:Phase):Stmt:=.goto fun _=>q
def machine : Phase→Stmt
  | .scan=>.pop .input (fun _ b=>b) (.branch Option.isSome
      (.push .reverse (fun b=>b.getD false) (.push .count (fun _=>false) (go .scan))) (go .restore))
  | .restore=>.pop .reverse (fun _ b=>b) (.branch Option.isSome
      (.push .input (fun b=>b.getD false) (go .restore)) (go .done))
  | .done=>.halt
def owners (xs rev count:List Bool):Bank→List Bool
 | .input=>xs | .reverse=>rev | .count=>count
def cfg (q:Option Phase) (r:Reg) (xs rev count:List Bool):Cfg:=⟨q,r,owners xs rev count⟩
theorem stack_calls (q:Phase):stackCalls (machine q)≤3:=by cases q <;> decide
set_option linter.unusedSimpArgs false in
theorem scanRun (xs rev cnt:List Bool) (r:Reg):
    Ticks (TM2.step machine) (xs.length+1) (cfg (some .scan) r xs rev cnt)
      (cfg (some .restore) none [] (xs.reverse++rev) (List.replicate xs.length false++cnt)):=by
  induction xs generalizing rev cnt r with
  | nil=>
    simpa using ticks_one (show TM2.step machine (cfg (some .scan) r [] rev cnt)=some (cfg (some .restore) none [] rev cnt) by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go])
  | cons x xs ih=>
    have hs:TM2.step machine (cfg (some .scan) r (x::xs) rev cnt)=some (cfg (some .scan) (some x) xs (x::rev) (false::cnt)):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
      funext k;cases k <;> rfl
    have ht:=ticks_join (ticks_one hs) (ih (x::rev) (false::cnt) (some x))
    have he:List.replicate xs.length false++false::cnt=List.replicate (xs.length+1) false++cnt:=by rw [List.replicate_succ',List.append_assoc];rfl
    rw [he] at ht
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht
set_option linter.unusedSimpArgs false in
theorem restoreRun (rev xs cnt:List Bool) (r:Reg):
    Ticks (TM2.step machine) (rev.length+1) (cfg (some .restore) r xs rev cnt)
      (cfg (some .done) none (rev.reverse++xs) [] cnt):=by
  induction rev generalizing xs r with
  | nil=>
    simpa using ticks_one (show TM2.step machine (cfg (some .restore) r xs [] cnt)=some (cfg (some .done) none xs [] cnt) by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go])
  | cons x rev ih=>
    have hs:TM2.step machine (cfg (some .restore) r xs (x::rev) cnt)=some (cfg (some .restore) (some x) (x::xs) rev cnt):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
      funext k;cases k <;> rfl
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ticks_join (ticks_one hs) (ih (x::xs) (some x))
theorem encoded (xs cnt:List Bool) (r:Reg):
    Ticks (TM2.step machine) (2*xs.length+3) (cfg (some .scan) r xs [] cnt)
      (cfg none none xs [] (List.replicate xs.length false++cnt)):=by
  have h:=scanRun xs [] cnt r
  simp only [List.append_nil] at h
  have h2:=restoreRun xs.reverse [] (List.replicate xs.length false++cnt) none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h2
  have h3:TM2.step machine (cfg (some .done) none xs [] (List.replicate xs.length false++cnt))=some (cfg none none xs [] (List.replicate xs.length false++cnt)):=rfl
  convert ticks_join (ticks_join h h2) (ticks_one h3) using 1
  omega
end SharpSparseBases.Algorithm.Binary.CompactIngressLength
