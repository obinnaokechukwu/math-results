module
public import SharpSparseBases.AlgorithmMachineFieldParse
import Mathlib.Tactic
/-! Actual inverse of the unary-length field parser. Input bits are
physically reversed, counted, prepended in original order, then prefixed
with the literal delimiter and unary length. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.FieldEmit
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | word | rev | count | out deriving DecidableEq, Repr, Fintype
inductive Phase | read | drain | prefix | length | done deriving DecidableEq, Repr, Fintype
instance : Inhabited Phase:=⟨.read⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .read=>.pop .word (fun _ b=>b) (.branch Option.isSome
      (.push .rev (fun b=>b.getD false) (.push .count (fun _=>true) (go .read))) (go .drain))
  | .drain=>.pop .rev (fun _ b=>b) (.branch Option.isSome
      (.push .out (fun b=>b.getD false) (go .drain)) (go .prefix))
  | .prefix=>.push .out (fun _=>false) (go .length)
  | .length=>.pop .count (fun _ b=>b) (.branch Option.isSome
      (.push .out (fun _=>true) (go .length)) (go .done))
  | .done=>.halt

def owners (word rev count out:List Bool):Bank→List Bool
  | .word=>word | .rev=>rev | .count=>count | .out=>out
def cfg (p:Option Phase) (r:Register) (word rev count out:List Bool):Cfg:=⟨p,r,owners word rev count out⟩

theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by cases p <;> decide
set_option linter.unusedSimpArgs false in
theorem readStep (x:Bool) (xs rev count out:List Bool) (r:Register):
    TM2.step machine (cfg (some .read) r (x::xs) rev count out)=
      some (cfg (some .read) (some x) xs (x::rev) (true::count) out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem readEnd (rev count out:List Bool) (r:Register):
    TM2.step machine (cfg (some .read) r [] rev count out)=
      some (cfg (some .drain) none [] rev count out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem readRun (xs rev count out:List Bool) (r:Register):
    Ticks (TM2.step machine) (xs.length+1) (cfg (some .read) r xs rev count out)
      (cfg (some .drain) none [] (xs.reverse++rev) (List.replicate xs.length true++count) out):=by
  induction xs generalizing rev count r with
  | nil=>simpa using ticks_one (readEnd rev count out r)
  | cons x xs ih=>
    have h:=ticks_join (ticks_one (readStep x xs rev count out r)) (ih (x::rev) (true::count) (some x))
    have e:List.replicate xs.length true++true::count=List.replicate (xs.length+1) true++count:=by rw [List.replicate_succ',List.append_assoc];rfl
    rw [e] at h
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

set_option linter.unusedSimpArgs false in
theorem drainStep (x:Bool) (rev count out:List Bool) (r:Register):
    TM2.step machine (cfg (some .drain) r [] (x::rev) count out)=
      some (cfg (some .drain) (some x) [] rev count (x::out)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem drainEnd (count out:List Bool) (r:Register):
    TM2.step machine (cfg (some .drain) r [] [] count out)=some (cfg (some .prefix) none [] [] count out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem drainRun (rev count out:List Bool) (r:Register):
    Ticks (TM2.step machine) (rev.length+1) (cfg (some .drain) r [] rev count out)
      (cfg (some .prefix) none [] [] count (rev.reverse++out)):=by
  induction rev generalizing out r with
  | nil=>simpa using ticks_one (drainEnd count out r)
  | cons x xs ih=>
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (drainStep x xs count out r)) (ih (x::out) (some x)))

set_option linter.unusedSimpArgs false in
theorem prefixStep (count out:List Bool):
    TM2.step machine (cfg (some .prefix) none [] [] count out)=
      some (cfg (some .length) none [] [] count (false::out)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem lenStep (x:Bool) (count out:List Bool) (r:Register):
    TM2.step machine (cfg (some .length) r [] [] (x::count) out)=
      some (cfg (some .length) (some x) [] [] count (true::out)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem lenEnd (out:List Bool) (r:Register):
    TM2.step machine (cfg (some .length) r [] [] [] out)=some (cfg (some .done) none [] [] [] out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem lenRun (count out:List Bool) (r:Register):
    Ticks (TM2.step machine) (count.length+1) (cfg (some .length) r [] [] count out)
      (cfg (some .done) none [] [] [] (List.replicate count.length true++out)):=by
  induction count generalizing out r with
  | nil=>simpa using ticks_one (lenEnd out r)
  | cons x xs ih=>
    have h:=ticks_join (ticks_one (lenStep x xs out r)) (ih (true::out) (some x))
    have he:List.replicate xs.length true++true::out=List.replicate (xs.length+1) true++out:=by rw [List.replicate_succ',List.append_assoc];rfl
    rw [he] at h
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem encoded_field (xs tail:List Bool) (r:Register):
    Ticks (TM2.step machine) (3*xs.length+5) (cfg (some .read) r xs [] [] tail)
      (cfg none none [] [] [] (FieldParse.wire xs++tail)):=by
  have h1:=readRun xs [] [] tail r
  simp only [List.append_nil] at h1
  have h2:=drainRun xs.reverse (List.replicate xs.length true) tail none
  simp only [List.length_reverse,List.reverse_reverse] at h2
  have h3:=ticks_one (prefixStep (List.replicate xs.length true) (xs++tail))
  have h4:=lenRun (List.replicate xs.length true) (false::(xs++tail)) none
  simp only [List.length_replicate] at h4
  have h5:TM2.step machine (cfg (some .done) none [] [] [] (List.replicate xs.length true++false::(xs++tail)))=
      some (cfg none none [] [] [] (List.replicate xs.length true++false::(xs++tail))):=rfl
  have H:=ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) (ticks_one h5)
  have he:xs.length+1+(xs.length+1)+1+(xs.length+1)+1=3*xs.length+5:=by omega
  rw [he] at H
  simpa [FieldParse.wire,List.append_assoc] using H

end SharpSparseBases.Algorithm.Binary.FieldEmit
