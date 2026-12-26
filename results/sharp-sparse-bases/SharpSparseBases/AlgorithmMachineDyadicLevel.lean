module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
import Mathlib.Tactic
/-! Actual dyadic multiplicity classifier. The physical low-endian count
word is reversed, leading zero bits discarded, and after the first one
every remaining bit contributes one unary level token. Zero has a
separate physical flag. The proof derives the literal source interval
2^v ≤ count < 2^(v+1), not a supplied class index. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DyadicLevel
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | word | reversed | flag | level deriving DecidableEq, Repr, Fintype
inductive Phase | reverse | find | measure | done deriving DecidableEq, Repr, Fintype
instance : Inhabited Phase:=⟨.reverse⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .reverse=>.pop .word (fun _ b=>b) (.branch Option.isSome
      (.push .reversed (fun b=>b.getD false) (go .reverse)) (go .find))
  | .find=>.pop .reversed (fun _ b=>b) (.branch (·=some true)
      (.push .flag (fun _=>true) (go .measure)) (.branch (·=some false) (go .find)
        (.push .flag (fun _=>false) (go .done))))
  | .measure=>.pop .reversed (fun _ b=>b) (.branch Option.isSome
      (.push .level (fun _=>true) (go .measure)) (go .done))
  | .done=>.halt
def owners (word reversed flag level:List Bool):Bank→List Bool
  | .word=>word | .reversed=>reversed | .flag=>flag | .level=>level
def cfg (p:Option Phase) (r:Register) (word reversed flag level:List Bool):Cfg:=⟨p,r,owners word reversed flag level⟩

def classify : List Bool→Bool×ℕ
  | []=>(false,0)
  | true::xs=>(true,xs.length)
  | false::xs=>classify xs

theorem value_append (xs ys:List Bool):value (xs++ys)=value xs+2^xs.length*value ys := by
  induction xs with
  | nil=>simp [value]
  | cons b bs ih=>simp only [List.cons_append,value,ih,List.length_cons,pow_succ',Nat.mul_assoc,Nat.mul_add];omega

theorem classify_exact (xs:List Bool) :
    ((classify xs).1=true ↔ 0<value xs.reverse) ∧
      ((classify xs).1=true→2^(classify xs).2≤value xs.reverse ∧ value xs.reverse<2^((classify xs).2+1)) ∧
      ((classify xs).1=false→value xs.reverse=0) := by
  induction xs with
  | nil=>simp [classify,value]
  | cons b xs ih=>
    cases b with
    | false=>simpa [classify,List.reverse_cons,value_append,value] using ih
    | true=>
      have h:=value_lt xs.reverse
      have hp:0<2^xs.length:=by positivity
      simp [classify,List.reverse_cons,value_append,value,pow_succ] at *
      omega

theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by cases p <;> decide

set_option linter.unusedSimpArgs false in
theorem reverseStep (x:Bool) (xs reversed:List Bool) (r:Register):
    TM2.step machine (cfg (some .reverse) r (x::xs) reversed [] [])=
      some (cfg (some .reverse) (some x) xs (x::reversed) [] []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem reverseEnd (reversed:List Bool) (r:Register):
    TM2.step machine (cfg (some .reverse) r [] reversed [] [])=
      some (cfg (some .find) none [] reversed [] []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
theorem reverseRun (xs reversed:List Bool) (r:Register):
    Ticks (TM2.step machine) (xs.length+1)
      (cfg (some .reverse) r xs reversed [] [])
      (cfg (some .find) none [] (xs.reverse++reversed) [] []):=by
  induction xs generalizing reversed r with
  | nil=>simpa using ticks_one (reverseEnd reversed r)
  | cons x xs ih=>simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (reverseStep x xs reversed r)) (ih (x::reversed) (some x)))

set_option linter.unusedSimpArgs false in
theorem findFalse (xs:List Bool) (r:Register):
    TM2.step machine (cfg (some .find) r [] (false::xs) [] [])=
      some (cfg (some .find) (some false) [] xs [] []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem findTrue (xs:List Bool) (r:Register):
    TM2.step machine (cfg (some .find) r [] (true::xs) [] [])=
      some (cfg (some .measure) (some true) [] xs [true] []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem findEnd (r:Register):
    TM2.step machine (cfg (some .find) r [] [] [] [])=
      some (cfg (some .done) none [] [] [false] []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem measureStep (x:Bool) (xs level:List Bool) (r:Register):
    TM2.step machine (cfg (some .measure) r [] (x::xs) [true] level)=
      some (cfg (some .measure) (some x) [] xs [true] (true::level)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem measureEnd (level:List Bool) (r:Register):
    TM2.step machine (cfg (some .measure) r [] [] [true] level)=
      some (cfg (some .done) none [] [] [true] level):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem measureRun (xs level:List Bool) (r:Register):
    Ticks (TM2.step machine) (xs.length+1)
      (cfg (some .measure) r [] xs [true] level)
      (cfg (some .done) none [] [] [true] (List.replicate xs.length true++level)):=by
  induction xs generalizing level r with
  | nil=>simpa using ticks_one (measureEnd level r)
  | cons x xs ih=>
    have H:=ticks_join (ticks_one (measureStep x xs level r)) (ih (true::level) (some x))
    have he:List.replicate xs.length true++true::level=List.replicate (xs.length+1) true++level:=by rw [List.replicate_succ',List.append_assoc];rfl
    rw [he] at H
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using H

theorem findRun (xs:List Bool) (r:Register):
    Ticks (TM2.step machine) (xs.length+1)
      (cfg (some .find) r [] xs [] [])
      (cfg (some .done) none [] [] [(classify xs).1] (List.replicate (classify xs).2 true)):=by
  induction xs generalizing r with
  | nil=>exact ticks_one (findEnd r)
  | cons b xs ih=>
    cases b with
    | false=>simpa [classify,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        (ticks_join (ticks_one (findFalse xs r)) (ih (some false)))
    | true=>simpa [classify,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        (ticks_join (ticks_one (findTrue xs r)) (measureRun xs [] (some true)))

theorem encoded_level (xs:List Bool):
    Ticks (TM2.step machine) (2*xs.length+3)
      (cfg (some .reverse) none xs [] [] [])
      (cfg none none [] [] [(classify xs.reverse).1] (List.replicate (classify xs.reverse).2 true)) := by
  have h1:=reverseRun xs [] none
  simp only [List.append_nil] at h1
  have h2:=findRun xs.reverse none
  rw [List.length_reverse] at h2
  have h3:TM2.step machine (cfg (some .done) none [] [] [(classify xs.reverse).1] (List.replicate (classify xs.reverse).2 true))=
      some (cfg none none [] [] [(classify xs.reverse).1] (List.replicate (classify xs.reverse).2 true)):=rfl
  have H:=ticks_join (ticks_join h1 h2) (ticks_one h3)
  have he:xs.length+1+(xs.length+1)+1=2*xs.length+3:=by omega
  rw [he] at H
  exact H

theorem encoded_count_class (w c:ℕ) (h:c<2^w):
    ∃b v,(b=true↔0<c) ∧ (b=true→2^v≤c ∧ c<2^(v+1)) ∧
      (b=false→c=0) ∧
      Ticks (TM2.step machine) (2*w+3)
        (cfg (some .reverse) none (bits w c) [] [] [])
        (cfg none none [] [] [b] (List.replicate v true)):=by
  have hx:=classify_exact (bits w c).reverse
  rw [List.reverse_reverse,value_bits h] at hx
  exact ⟨_,_,hx.1,hx.2.1,hx.2.2,by simpa [bits_length] using encoded_level (bits w c)⟩

end SharpSparseBases.Algorithm.Binary.DyadicLevel
