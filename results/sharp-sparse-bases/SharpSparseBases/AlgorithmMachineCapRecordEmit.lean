module
public import SharpSparseBases.AlgorithmMachineCompactCopy
import Mathlib.Tactic

/-! Physical source cap-record emission from one retained unary
parameter. Delimiters are actual pushes; every count token is read,
saved, converted to a true cap token, then restored to its owner.
The resulting record is prepended to the existing cap stream. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CapRecordEmit
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | count | saved | out deriving DecidableEq,Repr,Fintype
inductive Phase | start | take | restore | header | done deriving DecidableEq,Repr,Fintype,Inhabited
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def machine:Phase→Stmt
  | .start=>.push .out (fun _=>false) (.goto fun _=>.take)
  | .take=>.pop .count (fun _ x=>x) (.branch Option.isSome
      (.push .saved (fun x=>x.getD false) (.push .out (fun _=>true) (.goto fun _=>.take)))
      (.goto fun _=>.restore))
  | .restore=>.pop .saved (fun _ x=>x) (.branch Option.isSome
      (.push .count (fun x=>x.getD false) (.goto fun _=>.restore)) (.goto fun _=>.header))
  | .header=>.push .out (fun _=>true) (.goto fun _=>.done)
  | .done=>.halt
def owners (count saved out:List Bool):Bank→List Bool | .count=>count | .saved=>saved | .out=>out
def cfg (p:Option Phase) (r:Register) (count saved out:List Bool):Cfg:=⟨p,r,owners count saved out⟩
def record (n:ℕ):List Bool:=true::List.replicate n true++[false]
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by cases p <;> decide
set_option linter.unusedSimpArgs false in
theorem take_run (count saved out:List Bool) (r:Register):
    Ticks (TM2.step machine) (count.length+1) (cfg (some .take) r count saved out)
      (cfg (some .restore) none [] (count.reverse++saved) (List.replicate count.length true++out)) :=by
  induction count generalizing saved out r with
  | nil=>apply ticks_one;simp [machine,TM2.step,TM2.stepAux,cfg,owners]
  | cons x xs ih=>
    have h:TM2.step machine (cfg (some .take) r (x::xs) saved out)=
        some (cfg (some .take) (some x) xs (x::saved) (true::out)):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
      funext k;cases k <;> rfl
    have h':=ih (x::saved) (true::out) (some x)
    simpa [List.reverse_cons,List.replicate_succ',List.append_assoc,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using Ticks.cons h h'
set_option linter.unusedSimpArgs false in
theorem restore_run (count saved out:List Bool) (r:Register):
    Ticks (TM2.step machine) (saved.length+1) (cfg (some .restore) r count saved out)
      (cfg (some .header) none (saved.reverse++count) [] out) :=by
  induction saved generalizing count r with
  | nil=>apply ticks_one;simp [machine,TM2.step,TM2.stepAux,cfg,owners]
  | cons x xs ih=>
    have h:TM2.step machine (cfg (some .restore) r count (x::xs) out)=
        some (cfg (some .restore) (some x) (x::count) xs out):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
      funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using Ticks.cons h (ih (x::count) (some x))
set_option linter.unusedSimpArgs false in
theorem encoded (count out:List Bool) (r:Register):
    Ticks (TM2.step machine) (2*count.length+5) (cfg (some .start) r count [] out)
      (cfg none none count [] (record count.length++out)) :=by
  have h₁:TM2.step machine (cfg (some .start) r count [] out)=some (cfg (some .take) r count [] (false::out)):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
    funext k;cases k <;> rfl
  have h₂:=take_run count [] (false::out) r
  simp only [List.append_nil] at h₂
  have h₃:=restore_run [] count.reverse (List.replicate count.length true++false::out) none
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h₃
  have h₄:TM2.step machine (cfg (some .header) none count [] (List.replicate count.length true++false::out))=
      some (cfg (some .done) none count [] (record count.length++out)):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,record,Function.update]
    funext k;cases k <;> rfl
  have h₅:TM2.step machine (cfg (some .done) none count [] (record count.length++out))=
      some (cfg none none count [] (record count.length++out)):=rfl
  have h:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_one h₁) h₂) h₃) (ticks_one h₄)) (ticks_one h₅)
  convert h using 1;omega
end SharpSparseBases.Algorithm.Binary.CapRecordEmit
