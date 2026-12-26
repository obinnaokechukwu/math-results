module
public import SharpSparseBases.AlgorithmMachineMultiplierTape

/-! Paid reverse-oriented ownership transfer. The actual source word is
consumed by one pop/push per bit and physically becomes the reverse word
for the schoolbook multiplier input. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ReverseMove
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | word | out deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | move | done deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
def go (p : Phase) : Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .move=>.pop .word (fun _ x=>x) (.branch Option.isSome
      (.push .out (fun x=>x.getD false) (go .move)) (go .done))
  | .done=>.halt
def owners (word out : List Bool) : ∀ k,List (Alphabet k)
  | .word=>word | .out=>out
def cfg (p : Option Phase) (r : Register) (word out : List Bool) : Cfg := ⟨p,r,owners word out⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by cases p <;> decide
set_option linter.unusedSimpArgs false in
theorem encoded (word out : List Bool) (r : Register) :
    Ticks (TM2.step machine) (word.length+2)
      (cfg (some .move) r word out) (cfg none none [] (word.reverse++out)) := by
  induction word generalizing out r with
  | nil=>
    have h₁ : TM2.step machine (cfg (some .move) r [] out)=some (cfg (some .done) none [] out) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
    have h₂ : TM2.step machine (cfg (some .done) none [] out)=some (cfg none none [] out) := rfl
    exact Ticks.cons h₁ (ticks_one h₂)
  | cons a word ih=>
    have h : TM2.step machine (cfg (some .move) r (a::word) out)=
        some (cfg (some .move) (some a) word (a::out)) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
      funext k
      cases k <;> rfl
    exact (by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h (ih (a::out) (some a)))

end SharpSparseBases.Algorithm.Binary.ReverseMove
