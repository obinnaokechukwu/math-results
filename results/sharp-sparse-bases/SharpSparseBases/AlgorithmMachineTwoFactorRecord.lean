module
public import SharpSparseBases.AlgorithmMachineTwoFactorLoop

/-! Paid conversion of the factor generator's reversed compact factor
word into one forward CompactFactor record, prepended to the existing
record stream. Both empty-field markers and the outer marker are real. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFactorRecord
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | word | work | out deriving DecidableEq,Repr,Fintype
inductive Phase | reverse | emit | done deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def go (p : Phase):Stmt:=.goto fun _=>p
def machine : Phase→Stmt
  | .reverse=>.pop .word (fun _ x=>x) (.branch Option.isSome
      (.push .work (fun r=>r.getD false) (go .reverse))
      (.push .out (fun _=>false) (.push .out (fun _=>false) (go .emit))))
  | .emit=>.pop .work (fun _ x=>x) (.branch Option.isSome
      (.push .out (fun r=>r.getD false) (.push .out (fun _=>true) (go .emit)))
      (.push .out (fun _=>true) (go .done)))
  | .done=>.halt
def owners (word work out : List Bool):Bank→List Bool
  | .word=>word | .work=>work | .out=>out
def cfg (p : Phase) (r : Reg) (word work out : List Bool):Cfg:=⟨some p,r,owners word work out⟩
theorem stack_calls (p : Phase):stackCalls (machine p)≤3 := by cases p <;> decide
def pairs (word : List Bool):List Bool:=word.flatMap (fun x=>[true,x])
theorem bitField_eq (word : List Bool):CoeffLoad.bitField word=pairs word++[false] := by
  induction word with
  | nil=>rfl
  | cons a word ih=>simp [CoeffLoad.bitField,pairs] at ih ⊢;exact ih
set_option linter.unusedSimpArgs false in
private theorem reverse_run (word work out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (word.length+1) (cfg .reverse r word work out)
      (cfg .emit none [] (word.reverse++work) (false::false::out)) := by
  induction word generalizing work r with
  | nil=>
    apply ticks_one
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
    funext q;cases q <;> rfl
  | cons a word ih=>
    have h : TM2.step machine (cfg .reverse r (a::word) work out)=
        some (cfg .reverse (some a) word (a::work) out) := by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
      funext q;cases q <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Ticks.cons h (ih (a::work) (some a))

set_option linter.unusedSimpArgs false in
private theorem emit_run (work out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (work.length+2) (cfg .emit r [] work out)
      ⟨none,none,owners [] [] (true::pairs work.reverse++out)⟩ := by
  induction work generalizing out r with
  | nil=>
    have h : TM2.step machine (cfg .emit r [] [] out)=some (cfg .done none [] [] (true::out)) := by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
      funext q;cases q <;> rfl
    have h' : TM2.step machine (cfg .done none [] [] (true::out))=some ⟨none,none,owners [] [] (true::out)⟩:=rfl
    exact .cons h (.cons h' (.nil _))
  | cons a work ih=>
    have h : TM2.step machine (cfg .emit r [] (a::work) out)=
        some (cfg .emit (some a) [] work (true::a::out)) := by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
      funext q;cases q <;> rfl
    simpa [pairs,List.reverse_cons,List.flatMap_append,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Ticks.cons h (ih (true::a::out) (some a))

theorem encoded_record (word out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (2*word.length+3) (cfg .reverse r word.reverse [] out)
      ⟨none,none,owners [] [] (CompactRecord.record word []++out)⟩ := by
  have h:=reverse_run word.reverse [] out r
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h
  have h':=emit_run word (false::false::out) none
  have ht:=ticks_join h h'
  simpa [CompactRecord.record,bitField_eq,pairs,List.append_assoc,Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht
end SharpSparseBases.Algorithm.Binary.TwoFactorRecord
