module
public import SharpSparseBases.AlgorithmMachineProductTape

/-! # Physical preparation of ripple-adder input from two owned words.
Each bit is popped from its operand, pushed to reverse packet, then
physically reversed into the actual interleaved addition input. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.Packet
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | x | y | work | out
deriving DecidableEq, Repr, Fintype
inductive Phase | first | second (x : Bool) | drain | done | error
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def go (p : Phase) : Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .first=>.pop .x (fun _ b=>b) (.goto fun
    | none=>.drain | some b=>.second b)
  | .second x=>.pop .y (fun _ b=>b) (.branch Option.isSome
      (.push .work (fun _=>x) (.push .work (fun b=>b.getD false) (go .first))) (go .error))
  | .drain=>.pop .work (fun _ b=>b) (.branch Option.isSome
      (.push .out (fun b=>b.getD false) (go .drain)) (go .done))
  | .done | .error=>.halt

def owners (x y work out : List Bool) : ∀ b : Bank,List (Alphabet b)
  | .x=>x | .y=>y | .work=>work | .out=>out
def cfg (p : Option Phase) (r : Register) (x y work out : List Bool) : Cfg :=
  ⟨p,r,owners x y work out⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | second x=>cases x <;> decide
  | _=>decide

set_option linter.unusedSimpArgs false in
private theorem firstStep (x : Bool) (xs ys work out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .first) r (x::xs) ys work out) =
      some (cfg (some (.second x)) (some x) xs ys work out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext b
  cases b <;> rfl

set_option linter.unusedSimpArgs false in
private theorem secondStep (x y : Bool) (xs ys work out : List Bool) (r : Register) :
    TM2.step machine (cfg (some (.second x)) r xs (y::ys) work out) =
      some (cfg (some .first) (some y) xs ys (y::x::work) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext b
  cases b <;> rfl

set_option linter.unusedSimpArgs false in
private theorem firstEnd (work out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .first) r [] [] work out) =
      some (cfg (some .drain) none [] [] work out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem drainStep (a : Bool) (work out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .drain) r [] [] (a::work) out) =
      some (cfg (some .drain) (some a) [] [] work (a::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext b
  cases b <;> rfl

set_option linter.unusedSimpArgs false in
private theorem drainEnd (out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .drain) r [] [] [] out) =
      some (cfg (some .done) none [] [] [] out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem haltStep (out : List Bool) :
    TM2.step machine (cfg (some .done) none [] [] [] out) =
      some (cfg none none [] [] [] out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem pairRun (xs ys work out : List Bool) (h : xs.length=ys.length) (r : Register) :
    ∃ r',Ticks (TM2.step machine) (2*xs.length)
      (cfg (some .first) r xs ys work out)
      (cfg (some .first) r' [] [] ((ConditionalMachine.interleave xs ys).reverse++work) out) := by
  induction xs generalizing ys work r with
  | nil=>
    cases ys with
    | nil=>exact ⟨r,.nil _⟩
    | cons=>simp at h
  | cons x xs ih=>
    cases ys with
    | nil=>simp at h
    | cons y ys=>
      have hl : xs.length=ys.length := by simpa using h
      obtain ⟨r',ht⟩:=ih ys (y::x::work) hl (some y)
      have hs := Ticks.cons (firstStep x xs (y::ys) work out r)
        (Ticks.cons (secondStep x y xs ys work out (some x)) ht)
      refine ⟨r',?_⟩
      rw [show 2*(x::xs).length=2*xs.length+1+1 by simp;omega]
      simpa [ConditionalMachine.interleave,List.reverse_cons,List.append_assoc] using hs

theorem drainRun (work out : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) work.length
      (cfg (some .drain) r [] [] work out)
      (cfg (some .drain) r' [] [] [] (work.reverse++out)) := by
  induction work generalizing out r with
  | nil=>exact ⟨r,.nil _⟩
  | cons a work ih=>
    obtain ⟨r',ht⟩:=ih (a::out) (some a)
    exact ⟨r',by
      simpa [List.reverse_cons,List.append_assoc] using
        Ticks.cons (drainStep a work out r) ht⟩

theorem packet_run (xs ys : List Bool) (h : xs.length=ys.length) (r : Register) :
    Ticks (TM2.step machine) (4*xs.length+3)
      (cfg (some .first) r xs ys [] [])
      (cfg none none [] [] [] (ConditionalMachine.interleave xs ys)) := by
  let z:=ConditionalMachine.interleave xs ys
  obtain ⟨r₁,h₁⟩:=pairRun xs ys [] [] h r
  simp only [List.append_nil] at h₁
  have h₂:=ticks_one (firstEnd z.reverse [] r₁)
  obtain ⟨r₃,h₃⟩:=drainRun z.reverse [] none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h₃
  have h₄:=ticks_one (drainEnd z r₃)
  have h₅:=ticks_one (haltStep z)
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) h₅
  have hz : z.length=2*xs.length := ConditionalMachine.interleave_length xs ys h
  rw [hz] at ht
  rw [show 4*xs.length+3=2*xs.length+1+2*xs.length+1+1 by omega]
  exact ht

end SharpSparseBases.Algorithm.Binary.Packet
