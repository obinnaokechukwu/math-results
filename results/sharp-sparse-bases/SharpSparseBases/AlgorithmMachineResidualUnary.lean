module
public import SharpSparseBases.AlgorithmMachineMaskCount
import Mathlib.Tactic
/-! Exact physical unary count of residual membership bits, preserving
the original mask. Ends before the paid binary conversion of MaskCount. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ResidualUnary
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev Bank:=MaskCount.Bank
abbrev Phase:=MaskCount.Phase
abbrev Alphabet:=MaskCount.Alphabet
abbrev Register:=MaskCount.Register
abbrev Cfg:=MaskCount.Cfg
abbrev Stmt:=MaskCount.Stmt
abbrev cfg:=MaskCount.cfg
abbrev ones:=MaskCount.ones
abbrev ones_cons:=MaskCount.ones_cons
def machine:Phase→Stmt
  | .read b=>MaskCount.machine (.read b)
  | .restore b=>MaskCount.machine (.restore b)
  | _=>.halt
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | read s=>exact MaskCount.stack_calls (.read s)
  | restore s=>exact MaskCount.stack_calls (.restore s)
  | _=>simp [machine,stackCalls]
theorem readStep (seen x:Bool) (xs rev count word:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.read seen)) r (x::xs) rev count word [] [])=
      some (cfg (some (.read (seen||x))) (some x) xs (x::rev) (List.replicate x.toNat true++count) word [] []) := by
  exact MaskCount.readStep seen x xs rev count word r

set_option linter.unusedSimpArgs false in
theorem readEnd (seen:Bool) (rev count word:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.read seen)) r [] rev count word [] [])=
      some (cfg (some (.restore seen)) none [] rev count word [] []) := by
  exact MaskCount.readEnd seen rev count word r

theorem readRun (seen:Bool) (xs rev count word:List Bool) (r:Register) :
    Ticks (TM2.step machine) (xs.length+1)
      (cfg (some (.read seen)) r xs rev count word [] [])
      (cfg (some (.restore (seen||xs.any id))) none [] (xs.reverse++rev)
         (List.replicate (ones xs) true++count) word [] []) := by
  induction xs generalizing seen rev count r with
  | nil=>simpa [ones,MaskCount.ones] using ticks_one (readEnd seen rev count word r)
  | cons x xs ih=>
    have h1:=ticks_one (readStep seen x xs rev count word r)
    have h2:=ih (seen||x) (x::rev) (List.replicate x.toNat true++count) (some x)
    have H:=ticks_join h1 h2
    have he:List.replicate (ones xs) true++(List.replicate x.toNat true++count)=List.replicate (ones (x::xs)) true++count:=by
      
      change List.replicate (MaskCount.ones xs) true++(List.replicate x.toNat true++count)=List.replicate (MaskCount.ones (x::xs)) true++count
      rw [MaskCount.ones_cons,List.replicate_add,List.append_assoc]
    rw [he] at H
    simpa [List.reverse_cons,List.append_assoc,Bool.or_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using H

theorem restoreStep (seen x:Bool) (mask rev count word:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.restore seen)) r mask (x::rev) count word [] [])=
      some (cfg (some (.restore seen)) (some x) (x::mask) rev count word [] []) := by
  exact MaskCount.restoreStep seen x mask rev count word r

set_option linter.unusedSimpArgs false in
theorem restoreEnd (seen:Bool) (mask count word:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.restore seen)) r mask [] count word [] [])=
      some (cfg (some (.convert seen .next)) none mask [] count word [] []) := by
  exact MaskCount.restoreEnd seen mask count word r

theorem restoreRun (seen:Bool) (mask rev count word:List Bool) (r:Register) :
    Ticks (TM2.step machine) (rev.length+1)
      (cfg (some (.restore seen)) r mask rev count word [] [])
      (cfg (some (.convert seen .next)) none (rev.reverse++mask) [] count word [] []) := by
  induction rev generalizing mask r with
  | nil=>simpa using ticks_one (restoreEnd seen mask count word r)
  | cons x xs ih=>
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ticks_join (ticks_one (restoreStep seen x mask xs count word r)) (ih (x::mask) (some x))


theorem encoded_count (xs:List Bool):
    Ticks (TM2.step machine) (2*xs.length+3)
      (cfg (some (.read false)) none xs [] [] [] [] [])
      (cfg none none xs [] (List.replicate (ones xs) true) [] [] []) :=by
  have h1:=readRun false xs [] [] [] none
  simp only [Bool.false_or,List.append_nil] at h1
  have h2:=restoreRun (xs.any id) [] xs.reverse (List.replicate (ones xs) true) [] none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h2
  have h3:TM2.step machine (cfg (some (.convert (xs.any id) .next)) none xs [] (List.replicate (ones xs) true) [] [] [])=
    some (cfg none none xs [] (List.replicate (ones xs) true) [] [] []):=rfl
  convert ticks_join (ticks_join h1 h2) (ticks_one h3) using 1; omega

end SharpSparseBases.Algorithm.Binary.ResidualUnary
