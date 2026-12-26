module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
import Mathlib.Tactic
/-! Actual unary minimum, consumes both input token rows, saves one
token per paired pop, drains leftovers and physically returns the
minimum to the first owner. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UnaryMin
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | left | right | common deriving DecidableEq, Repr, Fintype
inductive Phase | left | right | drainLeft | drainRight | move | done deriving DecidableEq, Repr, Fintype
instance : Inhabited Phase:=⟨.left⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .left=>.pop .left (fun _ b=>b) (.branch Option.isSome (go .right) (go .drainRight))
  | .right=>.pop .right (fun _ b=>b) (.branch Option.isSome
      (.push .common (fun _=>true) (go .left)) (go .drainLeft))
  | .drainLeft=>.pop .left (fun _ b=>b) (.branch Option.isSome (go .drainLeft) (go .move))
  | .drainRight=>.pop .right (fun _ b=>b) (.branch Option.isSome (go .drainRight) (go .move))
  | .move=>.pop .common (fun _ b=>b) (.branch Option.isSome (.push .left (fun _=>true) (go .move)) (go .done))
  | .done=>.halt

def tokens (n:ℕ):List Bool:=List.replicate n true
def owners (a b c:ℕ):Bank→List Bool
  | .left=>tokens a | .right=>tokens b | .common=>tokens c
def cfg (p:Option Phase) (r:Register) (a b c:ℕ):Cfg:=⟨p,r,owners a b c⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by cases p <;> decide

set_option linter.unusedSimpArgs false in
theorem leftStep (a b c:ℕ) (r:Register):
    TM2.step machine (cfg (some .left) r (a+1) b c)=some (cfg (some .right) (some true) a b c):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,go,Function.update,List.replicate_succ]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem rightStep (a b c:ℕ):
    TM2.step machine (cfg (some .right) (some true) a (b+1) c)=some (cfg (some .left) (some true) a b (c+1)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,go,Function.update,List.replicate_succ]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem leftEnd (b c:ℕ) (r:Register):
    TM2.step machine (cfg (some .left) r 0 b c)=some (cfg (some .drainRight) none 0 b c):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,go,Function.update]
set_option linter.unusedSimpArgs false in
theorem rightEnd (a c:ℕ):
    TM2.step machine (cfg (some .right) (some true) a 0 c)=some (cfg (some .drainLeft) none a 0 c):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,go,Function.update]

set_option linter.unusedSimpArgs false in
theorem drainLeftStep (a c:ℕ) (r:Register):
    TM2.step machine (cfg (some .drainLeft) r (a+1) 0 c)=some (cfg (some .drainLeft) (some true) a 0 c):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,go,Function.update,List.replicate_succ]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem drainRightStep (b c:ℕ) (r:Register):
    TM2.step machine (cfg (some .drainRight) r 0 (b+1) c)=some (cfg (some .drainRight) (some true) 0 b c):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,go,Function.update,List.replicate_succ]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem drainLeftEnd (c:ℕ) (r:Register):
    TM2.step machine (cfg (some .drainLeft) r 0 0 c)=some (cfg (some .move) none 0 0 c):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,go,Function.update]
set_option linter.unusedSimpArgs false in
theorem drainRightEnd (c:ℕ) (r:Register):
    TM2.step machine (cfg (some .drainRight) r 0 0 c)=some (cfg (some .move) none 0 0 c):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,go,Function.update]

theorem drainLeftRun (a c:ℕ) (r:Register):
    Ticks (TM2.step machine) (a+1) (cfg (some .drainLeft) r a 0 c) (cfg (some .move) none 0 0 c):=by
  induction a generalizing r with
  | zero=>exact ticks_one (drainLeftEnd c r)
  | succ a ih=>simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (drainLeftStep a c r)) (ih (some true)))
theorem drainRightRun (b c:ℕ) (r:Register):
    Ticks (TM2.step machine) (b+1) (cfg (some .drainRight) r 0 b c) (cfg (some .move) none 0 0 c):=by
  induction b generalizing r with
  | zero=>exact ticks_one (drainRightEnd c r)
  | succ b ih=>simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (drainRightStep b c r)) (ih (some true)))

theorem pairRun (a b c:ℕ) (r:Register):
    Ticks (TM2.step machine) (a+b+2) (cfg (some .left) r a b c)
      (cfg (some .move) none 0 0 (c+min a b)):=by
  induction a generalizing b c r with
  | zero=>simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (leftEnd b c r)) (drainRightRun b c none))
  | succ a ih=>
    cases b with
    | zero=>simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        (ticks_join (ticks_join (ticks_one (leftStep a 0 c r)) (ticks_one (rightEnd a c))) (drainLeftRun a c none))
    | succ b=>
      have H:=ticks_join (ticks_join (ticks_one (leftStep a (b+1) c r)) (ticks_one (rightStep a b c))) (ih b (c+1) (some true))
      simpa [Nat.succ_min_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using H

set_option linter.unusedSimpArgs false in
theorem moveStep (a c:ℕ) (r:Register):
    TM2.step machine (cfg (some .move) r a 0 (c+1))=some (cfg (some .move) (some true) (a+1) 0 c):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,go,Function.update,List.replicate_succ]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem moveEnd (a:ℕ) (r:Register):
    TM2.step machine (cfg (some .move) r a 0 0)=some (cfg (some .done) none a 0 0):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,go,Function.update]
theorem moveRun (a c:ℕ) (r:Register):
    Ticks (TM2.step machine) (c+1) (cfg (some .move) r a 0 c)
      (cfg (some .done) none (a+c) 0 0):=by
  induction c generalizing a r with
  | zero=>simpa using ticks_one (moveEnd a r)
  | succ c ih=>simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (moveStep a c r)) (ih (a+1) (some true)))

theorem encoded_min (a b:ℕ) (r:Register):
    Ticks (TM2.step machine) (a+b+min a b+4)
      (cfg (some .left) r a b 0) (cfg none none (min a b) 0 0):=by
  have h1:=pairRun a b 0 r
  have h2:=moveRun 0 (min a b) none
  simp only [Nat.zero_add] at h1 h2
  have h3:TM2.step machine (cfg (some .done) none (min a b) 0 0)=some (cfg none none (min a b) 0 0):=rfl
  have H:=ticks_join (ticks_join h1 h2) (ticks_one h3)
  have he:a+b+2+(min a b+1)+1=a+b+min a b+4:=by omega
  rw [he] at H
  exact H
end SharpSparseBases.Algorithm.Binary.UnaryMin
