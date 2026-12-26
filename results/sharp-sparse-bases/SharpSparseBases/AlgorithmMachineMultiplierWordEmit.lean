module
public import SharpSparseBases.AlgorithmMachineMultiplierProduct

/-! Physical emission of one actual multiplier record, retaining the
original little-endian word. The aggregate is stored in reverse order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.MultiplierWordEmit
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | word | work | rev deriving DecidableEq, Repr, Fintype
inductive Phase | reverse | emit | done deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def go (p : Phase) : Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .reverse=>.pop .word (fun _ x=>x) (.branch Option.isSome
      (.push .work (fun r=>r.getD false) (go .reverse))
      (.push .rev (fun _=>true) (go .emit)))
  | .emit=>.pop .work (fun _ x=>x) (.branch Option.isSome
      (.push .word (fun r=>r.getD false) (.push .rev (fun _=>true) (.push .rev (fun r=>r.getD false) (go .emit))))
      (.push .rev (fun _=>false) (go .done)))
  | .done=>.load (fun _=>none) .halt
def owners (word work rev : List Bool) : Bank→List Bool | .word=>word | .work=>work | .rev=>rev
def cfg (p : Phase) (r : Reg) (word work rev : List Bool) : Cfg := ⟨some p,r,owners word work rev⟩
def record (word : List Bool) : List Bool := true::CoeffLoad.bitField word.reverse

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by cases p <;> decide

set_option linter.unusedSimpArgs false in
private theorem reverseStep (x : Bool) (word work rev : List Bool) (r : Reg) :
    TM2.step machine (cfg .reverse r (x::word) work rev)=some (cfg .reverse (some x) word (x::work) rev) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl
private theorem reverseRun (word work rev : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (word.length+1) (cfg .reverse r word work rev)
      (cfg .emit none [] (word.reverse++work) (true::rev)) := by
  induction word generalizing work r with
  | nil=>
    apply ticks_one
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
    funext k;cases k <;> rfl
  | cons x xs ih=>
    have ht:=Ticks.cons (reverseStep x xs work rev r) (ih (x::work) (some x))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

set_option linter.unusedSimpArgs false in
private theorem emitStep (x : Bool) (word work rev : List Bool) (r : Reg) :
    TM2.step machine (cfg .emit r word (x::work) rev)=some (cfg .emit (some x) (x::word) work (x::true::rev)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

private theorem emitRun (word work rev : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (work.length+2) (cfg .emit r word work rev)
      ⟨none,none,owners (work.reverse++word) [] ((CoeffLoad.bitField work).reverse++rev)⟩ := by
  induction work generalizing word rev r with
  | nil=>
    have h : TM2.step machine (cfg .emit r word [] rev)=some (cfg .done none word [] (false::rev)) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
      funext k;cases k <;> rfl
    have h' : TM2.step machine (cfg .done none word [] (false::rev))=some ⟨none,none,owners word [] (false::rev)⟩:=rfl
    exact .cons h (.cons h' (.nil _))
  | cons x xs ih=>
    have ht:=Ticks.cons (emitStep x word xs rev r) (ih (x::word) (x::true::rev) (some x))
    simpa [CoeffLoad.bitField,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem encoded_word (word rev : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (2*word.length+3) (cfg .reverse r word [] rev)
      ⟨none,none,owners word [] ((record word).reverse++rev)⟩ := by
  have h₁:=reverseRun word [] rev r
  simp only [List.append_nil] at h₁
  have h₂:=emitRun [] word.reverse (true::rev) none
  have hh:=ticks_join h₁ h₂
  simpa [record,List.reverse_cons,List.append_assoc,Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

end SharpSparseBases.Algorithm.Binary.MultiplierWordEmit
