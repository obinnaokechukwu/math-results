module
public import SharpSparseBases.AlgorithmMachineTrialList
import Mathlib.Tactic

/-! Physical concatenation of sentinel-terminated candidate queues. The prefix is
consumed, its one terminal false marker is removed, and its remaining bits
are prepended in their original order to the existing suffix. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CandidateQueueAppend
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | front | rev | out deriving DecidableEq, Repr, Fintype
inductive Phase | reverse | drop | append | done deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def machine : Phase → Stmt
  | .reverse => .pop .front (fun _ x=>x) (.branch Option.isSome
      (.push .rev (fun x=>x.getD false) (.goto fun _=>.reverse)) (.goto fun _=>.drop))
  | .drop => .pop .rev (fun _ x=>x) (.goto fun | some false=>.append | _=>.done)
  | .append => .pop .rev (fun _ x=>x) (.branch Option.isSome
      (.push .out (fun x=>x.getD false) (.goto fun _=>.append)) (.goto fun _=>.done))
  | .done => .halt
def owners (front rev out:List Bool):Bank→List Bool
  | .front=>front | .rev=>rev | .out=>out
def cfg (p:Option Phase) (r:Register) (front rev out:List Bool):Cfg:=⟨p,r,owners front rev out⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by cases p <;> decide
theorem reverseRun (xs rev out:List Bool) (r:Register):
    Ticks (TM2.step machine) (xs.length+1) (cfg (some .reverse) r xs rev out)
      (cfg (some .drop) none [] (xs.reverse++rev) out):=by
  induction xs generalizing rev r with
  | nil => exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update])
  | cons x xs ih =>
    have h : TM2.step machine (cfg (some .reverse) r (x::xs) rev out) =
        some (cfg (some .reverse) (some x) xs (x::rev) out):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
      funext k; cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using
      ticks_join (ticks_one h) (ih (x::rev) (some x))
theorem appendRun (xs out:List Bool) (r:Register):
    Ticks (TM2.step machine) (xs.length+1) (cfg (some .append) r [] xs out)
      (cfg (some .done) none [] [] (xs.reverse++out)):=by
  induction xs generalizing out r with
  | nil => exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update])
  | cons x xs ih =>
    have h : TM2.step machine (cfg (some .append) r [] (x::xs) out) =
        some (cfg (some .append) (some x) [] xs (x::out)):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
      funext k; cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using
      ticks_join (ticks_one h) (ih (x::out) (some x))
theorem encoded (xs out:List Bool) (r:Register):
    Ticks (TM2.step machine) (2*xs.length+5)
      (cfg (some .reverse) r (xs++[false]) [] out)
      (cfg none none [] [] (xs++out)):=by
  have h1:=reverseRun (xs++[false]) [] out r
  simp only [List.reverse_append,List.reverse_singleton,List.append_nil,List.singleton_append,List.length_append,List.length_singleton] at h1
  have h2:TM2.step machine (cfg (some .drop) none [] (false::xs.reverse) out)=
      some (cfg (some .append) (some false) [] xs.reverse out):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners]
    funext k; cases k <;> rfl
  have h3:=appendRun xs.reverse out (some false)
  simp only [List.length_reverse,List.reverse_reverse] at h3
  have h4:TM2.step machine (cfg (some .done) none [] [] (xs++out))=
      some (cfg none none [] [] (xs++out)):=rfl
  convert ticks_join (ticks_join (ticks_join h1 (ticks_one h2)) h3) (ticks_one h4) using 1
  omega
def payload : List (List Bool) → List Bool
  | []=>[]
  | b::bs=>true::(FieldParse.wire b++payload bs)
theorem queue_payload (bs:List (List Bool)):TrialList.queueWire bs=payload bs++[false]:=by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>simp [TrialList.queueWire,payload,ih,List.append_assoc]
theorem payload_append (a b:List (List Bool)):payload (a++b)=payload a++payload b:=by
  induction a with
  | nil=>rfl
  | cons x a ih=>simp [payload,ih,List.append_assoc]
theorem encoded_queue (a b:List (List Bool)) (r:Register):
    Ticks (TM2.step machine) (2*(payload a).length+5)
      (cfg (some .reverse) r (TrialList.queueWire a) [] (TrialList.queueWire b))
      (cfg none none [] [] (TrialList.queueWire (a++b))):=by
  rw [queue_payload a,queue_payload b,queue_payload (a++b),payload_append,List.append_assoc]
  exact encoded (payload a) (payload b++[false]) r
end SharpSparseBases.Algorithm.Binary.CandidateQueueAppend
