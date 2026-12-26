module
public import SharpSparseBases.AlgorithmMachineMultiplierWordEmit
public import SharpSparseBases.AlgorithmMachineUnaryBinary
public import SharpSparseBases.AlgorithmTwoFactorialProduct

/-! Physical multiplication-record generator from binary i and unary n,
emitting i+1,...,i+n, without any precomputed factorial factors. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.FactorialRange
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

inductive Bank | emit (k : MultiplierWordEmit.Bank) | incCount | incWork | remaining | out
deriving DecidableEq, Repr, Fintype
inductive Phase | next | inc (p : UnaryBinary.Phase) | emit (p : MultiplierWordEmit.Phase) | reverse | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def incSlot : UnaryBinary.Bank→Bank | .count=>.incCount | .word=>.emit .word | .work=>.incWork
def incLayout : Layout UnaryBinary.Alphabet Alphabet :=
  ⟨⟨incSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def emitLayout : Layout MultiplierWordEmit.Alphabet Alphabet :=
  ⟨⟨Bank.emit,fun _ _ h=>Bank.emit.inj h⟩,fun _=>Equiv.refl Bool⟩
def go (p : Phase) : Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .next=>.pop .remaining (fun _ x=>x) (.branch Option.isSome
      (.push .incCount (fun _=>true) (.load (fun _=>none) (go (.inc .next)))) (go .reverse))
  | .inc p=>relocate incLayout Phase.inc (fun _=>.emit .reverse) (UnaryBinary.machine p)
  | .emit p=>relocate emitLayout Phase.emit (fun _=>.next) (MultiplierWordEmit.machine p)
  | .reverse=>.pop (.emit .rev) (fun _ x=>x) (.branch Option.isSome
      (.push .out (fun r=>r.getD false) (go .reverse)) (go .done))
  | .done=>.halt
def owners (word inc rem rev out : List Bool) : Bank→List Bool
  | .emit j=>MultiplierWordEmit.owners word [] rev j
  | .incCount=>inc | .incWork=>[] | .remaining=>rem | .out=>out
def cfg (p : Phase) (r : Reg) (word inc rem rev out : List Bool) : Cfg :=
  ⟨some p,r,owners word inc rem rev out⟩

def input (w i n : ℕ) : Cfg := cfg .next none (bits w i) [] (List.replicate n true) [] [false]
def output (w i n : ℕ) : Cfg := ⟨none,none,owners (bits w (i+n)) [] [] []
  (MultiplierProduct.wire w (factorialTail i n))⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | inc p=>rw [machine,relocate_calls];exact (UnaryBinary.stack_calls p).trans (by decide)
  | emit p=>rw [machine,relocate_calls];exact MultiplierWordEmit.stack_calls p
  | next | reverse | done=>decide

private theorem incGet {s : Bank→List Bool} {t : UnaryBinary.Bank→List Bool}
    (h : project incLayout s=t) (k : UnaryBinary.Bank) : s (incSlot k)=t k := by
  have hh:=congrFun h k;change (s (incSlot k)).map id=t k at hh;simpa using hh
private theorem emitGet {s : Bank→List Bool} {t : MultiplierWordEmit.Bank→List Bool}
    (h : project emitLayout s=t) (k : MultiplierWordEmit.Bank) : s (.emit k)=t k := by
  have hh:=congrFun h k;change (s (.emit k)).map id=t k at hh;simpa using hh

set_option linter.unusedSimpArgs false in
private theorem nextStep (x : Bool) (word rem rev out : List Bool) (r : Reg) :
    TM2.step machine (cfg .next r word [] (x::rem) rev out)=some (cfg (.inc .next) none word [true] rem rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,MultiplierWordEmit.owners,go,Function.update]
  funext k;cases k <;> rfl

theorem one_factor (w i : ℕ) (x : Bool) (rem rev out : List Bool) (r : Reg) (h : i+1<2^w) :
    Ticks (TM2.step machine) (4*w+9) (cfg .next r (bits w i) [] (x::rem) rev out)
      (cfg .next none (bits w (i+1)) [] rem ((MultiplierWordEmit.record (bits w (i+1))).reverse++rev) out) := by
  have h₁:=ticks_one (nextStep x (bits w i) rem rev out r)
  have hi:=UnaryBinary.convert_run w i [true] none (by simpa using h)
  have hr : Related incLayout Phase.inc (fun _=>.emit .reverse)
      (UnaryBinary.cfg .next none [true] (bits w i) [])
      (cfg (.inc .next) none (bits w i) [true] rem rev out) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners (bits w i) [true] rem rev out) (incSlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next incLayout Phase.inc (fun _=>.emit .reverse)
    UnaryBinary.machine machine (fun _=>rfl) hi hr
  have heq : s=owners (bits w (i+1)) [] rem rev out := by
    funext k
    cases k with
    | incCount=>exact incGet hsv .count
    | incWork=>exact incGet hsv .work
    | remaining | out=>apply hsf;intro k;cases k <;> decide
    | emit j=>cases j with
      | word=>exact incGet hsv .word
      | work | rev=>apply hsf;intro k;cases k <;> decide
  subst s
  have he:=MultiplierWordEmit.encoded_word (bits w (i+1)) rev none
  have hr' : Related emitLayout Phase.emit (fun _=>.next)
      (MultiplierWordEmit.cfg .reverse none (bits w (i+1)) [] rev)
      ⟨some (.emit .reverse),none,owners (bits w (i+1)) [] rem rev out⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners (bits w (i+1)) [] rem rev out) (.emit k)).map id=_
    rw [List.map_id];rfl
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next emitLayout Phase.emit (fun _=>.next)
    MultiplierWordEmit.machine machine (fun _=>rfl) he hr'
  have heq' : t=owners (bits w (i+1)) [] rem ((MultiplierWordEmit.record (bits w (i+1))).reverse++rev) out := by
    funext k
    cases k with
    | emit j=>exact emitGet htv j
    | incCount | incWork | remaining | out=>apply htf;intro j;cases j <;> decide +revert
  subst t
  have hfin:=ticks_join (ticks_join h₁ hs) ht
  simp only [List.length_singleton,bits_length,Nat.one_mul] at hfin
  convert hfin using 1
  · omega
  · rfl

set_option linter.unusedSimpArgs false in
private theorem reverseStep (x : Bool) (word rev out : List Bool) (r : Reg) :
    TM2.step machine (cfg .reverse r word [] [] (x::rev) out)=some (cfg .reverse (some x) word [] [] rev (x::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,MultiplierWordEmit.owners,go,Function.update]
  funext k;cases k <;> first | rfl | (rename_i j;cases j <;> rfl)

theorem reverse_run (word rev out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (rev.length+2) (cfg .reverse r word [] [] rev out)
      ⟨none,none,owners word [] [] [] (rev.reverse++out)⟩ := by
  induction rev generalizing out r with
  | nil=>
    have h : TM2.step machine (cfg .reverse r word [] [] [] out)=some (cfg .done none word [] [] [] out) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,MultiplierWordEmit.owners,go]
    have h' : TM2.step machine (cfg .done none word [] [] [] out)=some ⟨none,none,owners word [] [] [] out⟩:=rfl
    exact .cons h (.cons h' (.nil _))
  | cons x xs ih=>
    have ht:=Ticks.cons (reverseStep x word xs out r) (ih (x::out) (some x))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem record_length (w x : ℕ) : (MultiplierWordEmit.record (bits w x)).length=2*w+2 := by
  unfold MultiplierWordEmit.record
  have h (l : List Bool) : (CoeffLoad.bitField l).length=2*l.length+1 := by
    induction l <;> simp_all [CoeffLoad.bitField,Nat.mul_succ]
  rw [List.length_cons,h,List.length_reverse,bits_length]

theorem scan_range (w i n : ℕ) (rev out : List Bool) (r : Reg) (h : i+n<2^w) :
    Ticks (TM2.step machine) (n*(6*w+11)+rev.length+3)
      (cfg .next r (bits w i) [] (List.replicate n true) rev out)
      ⟨none,none,owners (bits w (i+n)) [] [] []
        (rev.reverse++(factorialTail i n).flatMap (fun x=>MultiplierWordEmit.record (bits w x))++out)⟩ := by
  induction n generalizing i rev r with
  | zero=>
    have h₁ : TM2.step machine (cfg .next r (bits w i) [] [] rev out)=some (cfg .reverse none (bits w i) [] [] rev out) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go]
    have h₂:=reverse_run (bits w i) rev out none
    simpa [factorialTail,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one h₁) h₂
  | succ n ih=>
    have h₁:=one_factor w i true (List.replicate n true) rev out r (by omega)
    have h₂:=ih (i+1) ((MultiplierWordEmit.record (bits w (i+1))).reverse++rev) none (by omega)
    have ht:=ticks_join h₁ h₂
    rw [factorialTail_cons]
    simp only [List.length_append,List.length_reverse,record_length,List.reverse_append,List.reverse_reverse] at ht
    convert ht using 1
    · rw [Nat.add_mul]
      omega
    · simp [List.replicate_succ]
    · simp [List.append_assoc,Nat.add_comm,Nat.add_left_comm]

theorem encoded_range (w i n : ℕ) (h : i+n<2^w) :
    Ticks (TM2.step machine) (n*(6*w+11)+3) (input w i n) (output w i n) := by
  simpa [input,output,MultiplierProduct.wire,MultiplierWordEmit.record] using scan_range w i n [] [false] none h

end SharpSparseBases.Algorithm.Binary.FactorialRange
