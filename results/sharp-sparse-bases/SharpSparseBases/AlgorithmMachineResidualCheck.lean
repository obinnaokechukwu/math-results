module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
public import SharpSparseBases.AlgorithmMachineBitmap
import Mathlib.Tactic
/-! Actual preserved OR scan of the current residual mask. No count,
flag or empty-residual oracle is provided by the input. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ResidualCheck
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | word | saved deriving DecidableEq,Repr,Fintype
inductive Phase | scan (seen:Bool) | restore (seen:Bool) | done (seen:Bool)
deriving DecidableEq,Repr,Fintype
instance:Inhabited Phase:=⟨.scan false⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def machine:Phase→Stmt
  | .scan seen=>.pop .word (fun _ x=>x) (.branch Option.isSome
      (.push .saved (fun x=>x.getD false) (.goto fun x=>.scan (seen||x.getD false)))
      (.goto fun _=>.restore seen))
  | .restore seen=>.pop .saved (fun _ x=>x)
      (.branch Option.isSome (.push .word (fun x=>x.getD false) (.goto fun _=>.restore seen)) (.goto fun _=>.done seen))
  | .done seen=>.load (fun _=>some seen) .halt

def owners (word saved:List Bool):Bank→List Bool
  | .word=>word | .saved=>saved
def cfg (p:Option Phase) (v:Register) (word saved:List Bool):Cfg:=⟨p,v,owners word saved⟩
theorem scanStep (seen x:Bool) (xs saved:List Bool) (v:Register):
    TM2.step machine (cfg (some (.scan seen)) v (x::xs) saved)=
      some (cfg (some (.scan (seen||x))) (some x) xs (x::saved)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl
theorem scanEnd (seen:Bool) (saved:List Bool) (v:Register):
    TM2.step machine (cfg (some (.scan seen)) v [] saved)=some (cfg (some (.restore seen)) none [] saved):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
theorem scanRun (xs saved:List Bool) (seen:Bool) (v:Register):
    Ticks (TM2.step machine) (xs.length+1) (cfg (some (.scan seen)) v xs saved)
      (cfg (some (.restore (seen||xs.any id))) none [] (xs.reverse++saved)):=by
  induction xs generalizing saved seen v with
  | nil=>simpa using ticks_one (scanEnd seen saved v)
  | cons x xs ih=>
    have h:=ticks_join (ticks_one (scanStep seen x xs saved v)) (ih (x::saved) (seen||x) (some x))
    simpa [Bool.or_assoc,List.reverse_cons,List.append_assoc,Nat.add_comm] using h
theorem restoreStep (seen x:Bool) (word saved:List Bool) (v:Register):
    TM2.step machine (cfg (some (.restore seen)) v word (x::saved))=
      some (cfg (some (.restore seen)) (some x) (x::word) saved):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl
theorem restoreEnd (seen:Bool) (word:List Bool) (v:Register):
    TM2.step machine (cfg (some (.restore seen)) v word [])=some (cfg (some (.done seen)) none word []):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
theorem restoreRun (word saved:List Bool) (seen:Bool) (v:Register):
    Ticks (TM2.step machine) (saved.length+1) (cfg (some (.restore seen)) v word saved)
      (cfg (some (.done seen)) none (saved.reverse++word) []):=by
  induction saved generalizing word v with
  | nil=>simpa using ticks_one (restoreEnd seen word v)
  | cons x xs ih=>
    have h:=ticks_join (ticks_one (restoreStep seen x word xs v)) (ih (x::word) (some x))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using h
theorem encoded (xs:List Bool):
    Ticks (TM2.step machine) (2*xs.length+3) (cfg (some (.scan false)) none xs [])
      (cfg none (some (xs.any id)) xs []):=by
  have h1:=scanRun xs [] false none
  simp only [Bool.false_or,List.append_nil] at h1
  have h2:=restoreRun [] xs.reverse (xs.any id) none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h2
  have h3:Ticks (TM2.step machine) 1 (cfg (some (.done (xs.any id))) none xs []) (cfg none (some (xs.any id)) xs []):=ticks_one rfl
  have h:=ticks_join (ticks_join h1 h2) h3
  convert h using 1
  omega
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by cases p <;> simp [machine,stackCalls]
theorem bitmap_any {C:ℕ} (r:Finset (Fin C)):
    (Bitmap.mask r).any id=decide r.Nonempty:=by
  apply Bool.eq_iff_iff.mpr
  simp [Bitmap.mask,List.any_eq_true,List.mem_ofFn]
  rfl
end SharpSparseBases.Algorithm.Binary.ResidualCheck
