module
public import SharpSparseBases.AlgorithmMachineStackLinker
import Mathlib.Tactic
/-! Actual one-hot axis mask from two unary odometer rank/complement
owners. Paid token scans prepend the higher zeros, one marker, then lower
zeros; both original token owners are physically restored. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AxisOneHot
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | lo | hi | saved | out deriving DecidableEq, Repr, Fintype
inductive Phase | read (hi:Bool) | restore (hi:Bool) | one | done deriving DecidableEq, Repr, Fintype
instance : Inhabited Phase:=⟨.read true⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def slot (hi:Bool):Bank:=if hi then .hi else .lo
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .read hi=>.pop (slot hi) (fun _ b=>b) (.branch Option.isSome
      (.push .saved (fun b=>b.getD false) (.push .out (fun _=>false) (go (.read hi)))) (go (.restore hi)))
  | .restore hi=>.pop .saved (fun _ b=>b) (.branch Option.isSome
      (.push (slot hi) (fun b=>b.getD false) (go (.restore hi))) (go (if hi then .one else .done)))
  | .one=>.push .out (fun _=>true) (go (.read false))
  | .done=>.halt
def owners (lo hi saved out:List Bool):Bank→List Bool
  | .lo=>lo | .hi=>hi | .saved=>saved | .out=>out
def cfg (p:Option Phase) (r:Register) (lo hi saved out:List Bool):Cfg:=⟨p,r,owners lo hi saved out⟩
def state (p:Option Phase) (r:Register) (which:Bool) (tokens other saved out:List Bool):Cfg:=
  if which then cfg p r other tokens saved out else cfg p r tokens other saved out
def oneHot (lo hi:ℕ):List Bool:=List.replicate lo false++[true]++List.replicate hi false

theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | read b=>cases b <;> decide
  | restore b=>cases b <;> decide
  | one=>decide
  | done=>decide

set_option linter.unusedSimpArgs false in
theorem readStep (b x:Bool) (tokens other saved out:List Bool) (r:Register):
    TM2.step machine (state (some (.read b)) r b (x::tokens) other saved out)=
      some (state (some (.read b)) (some x) b tokens other (x::saved) (false::out)) := by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,state,cfg,owners,slot,go,Function.update]
  all_goals funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem readEnd (b:Bool) (other saved out:List Bool) (r:Register):
    TM2.step machine (state (some (.read b)) r b [] other saved out)=
      some (state (some (.restore b)) none b [] other saved out) := by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,state,cfg,owners,slot,go,Function.update]

theorem readRun (b:Bool) (tokens other saved out:List Bool) (r:Register):
    Ticks (TM2.step machine) (tokens.length+1)
      (state (some (.read b)) r b tokens other saved out)
      (state (some (.restore b)) none b [] other (tokens.reverse++saved) (List.replicate tokens.length false++out)) := by
  induction tokens generalizing saved out r with
  | nil=>simpa using ticks_one (readEnd b other saved out r)
  | cons x xs ih=>
    have H:=ticks_join (ticks_one (readStep b x xs other saved out r)) (ih (x::saved) (false::out) (some x))
    have he:List.replicate xs.length false++false::out=List.replicate (xs.length+1) false++out:=by rw [List.replicate_succ',List.append_assoc];rfl
    rw [he] at H
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using H

set_option linter.unusedSimpArgs false in
theorem restoreStep (b x:Bool) (tokens other saved out:List Bool) (r:Register):
    TM2.step machine (state (some (.restore b)) r b tokens other (x::saved) out)=
      some (state (some (.restore b)) (some x) b (x::tokens) other saved out):=by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,state,cfg,owners,slot,go,Function.update]
  all_goals funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem restoreEnd (b:Bool) (tokens other out:List Bool) (r:Register):
    TM2.step machine (state (some (.restore b)) r b tokens other [] out)=
      some (state (some (if b then .one else .done)) none b tokens other [] out):=by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,state,cfg,owners,slot,go,Function.update]

theorem restoreRun (b:Bool) (tokens other saved out:List Bool) (r:Register):
    Ticks (TM2.step machine) (saved.length+1)
      (state (some (.restore b)) r b tokens other saved out)
      (state (some (if b then .one else .done)) none b (saved.reverse++tokens) other [] out) := by
  induction saved generalizing tokens r with
  | nil=>simpa using ticks_one (restoreEnd b tokens other out r)
  | cons x xs ih=>simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (restoreStep b x tokens other xs out r)) (ih (x::tokens) (some x)))

set_option linter.unusedSimpArgs false in
theorem oneStep (lo hi out:List Bool):
    TM2.step machine (cfg (some .one) none lo hi [] out)=
      some (cfg (some (.read false)) none lo hi [] (true::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,slot,go,Function.update]
  funext k;cases k <;> rfl

theorem encoded_onehot (lo hi tail:List Bool) (r:Register):
    Ticks (TM2.step machine) (2*(lo.length+hi.length)+6)
      (cfg (some (.read true)) r lo hi [] tail)
      (cfg none none lo hi [] (oneHot lo.length hi.length++tail)) := by
  have h1:=readRun true hi lo [] tail r
  simp only [List.append_nil] at h1
  have h2:=restoreRun true [] lo hi.reverse (List.replicate hi.length false++tail) none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h2
  have h3:=ticks_one (oneStep lo hi (List.replicate hi.length false++tail))
  have h4:=readRun false lo hi [] (true::(List.replicate hi.length false++tail)) none
  simp only [List.append_nil] at h4
  have h5:=restoreRun false [] hi lo.reverse (List.replicate lo.length false++true::(List.replicate hi.length false++tail)) none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h5
  have h6:TM2.step machine (cfg (some .done) none lo hi [] (List.replicate lo.length false++true::(List.replicate hi.length false++tail)))=
      some (cfg none none lo hi [] (List.replicate lo.length false++true::(List.replicate hi.length false++tail))):=rfl
  have H:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) (ticks_one h6)
  have he:hi.length+1+(hi.length+1)+1+(lo.length+1)+(lo.length+1)+1=2*(lo.length+hi.length)+6:=by omega
  rw [he] at H
  simpa [oneHot,List.append_assoc,state] using H

theorem oneHot_length (lo hi:ℕ):(oneHot lo hi).length=lo+hi+1:=by simp [oneHot];omega

end SharpSparseBases.Algorithm.Binary.AxisOneHot
