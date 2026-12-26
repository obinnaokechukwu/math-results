module
public import SharpSparseBases.AlgorithmMachineMultiplierWordEmit
public import SharpSparseBases.AlgorithmMachineStackLinker
import Mathlib.Tactic
/-! Actual pivot miss factors. Each raw membership bit selects either the
unchanged padded s word or the unchanged padded s-1 word. Actual bitfield
records emitted in order and reversed back, no factor list supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotFactorWire
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | word (b:Bool) | flags | work | rev | out deriving DecidableEq, Repr, Fintype
inductive Phase | next | emit (b:Bool) (p:MultiplierWordEmit.Phase) | reverse | done
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def slot (b:Bool):MultiplierWordEmit.Bank→Bank | .word=>.word b | .work=>.work | .rev=>.rev
def layout (b:Bool):Layout MultiplierWordEmit.Alphabet Alphabet:=
  ⟨⟨slot b,by intro a c h;cases a <;> cases c <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .next=>.pop .flags (fun _ b=>b) (.branch Option.isSome (.goto fun b=>.emit (b.getD false) .reverse)
      (.push .rev (fun _=>false) (go .reverse)))
  | .emit b p=>relocate (layout b) (Phase.emit b) (fun _=>.next) (MultiplierWordEmit.machine p)
  | .reverse=>.pop .rev (fun _ b=>b) (.branch Option.isSome (.push .out (fun b=>b.getD false) (go .reverse)) (go .done))
  | .done=>.halt
def owners (word:Bool→List Bool) (flags rev out:List Bool):Bank→List Bool
  | .word b=>word b | .flags=>flags | .rev=>rev | .out=>out | .work=>[]
def cfg (q:Option Phase) (v:Register) (word:Bool→List Bool) (flags rev out:List Bool):Cfg:=⟨q,v,owners word flags rev out⟩
theorem stack_calls (q:Phase):stackCalls (machine q)≤4:=by
  cases q with
  | emit b p=>rw [machine,relocate_calls];exact MultiplierWordEmit.stack_calls p
  | _=>simp [machine,go,stackCalls]
theorem emitRun (b:Bool) (word:Bool→List Bool) (flags rev:List Bool) (v:Register):
    Ticks (TM2.step machine) (2*(word b).length+3)
      (cfg (some (.emit b .reverse)) v word flags rev [])
      (cfg (some .next) none word flags ((MultiplierWordEmit.record (word b)).reverse++rev) []):=by
  have h:=MultiplierWordEmit.encoded_word (word b) rev v
  have hr:Related (layout b) (Phase.emit b) (fun _=>.next)
      (MultiplierWordEmit.cfg .reverse v (word b) [] rev)
      (cfg (some (.emit b .reverse)) v word flags rev []):=by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _=_ <;> rw [List.map_id] <;> rfl
  obtain ⟨s,ht,hp,hf⟩:=halt_to_next (layout b) (Phase.emit b) (fun _=>.next)
    MultiplierWordEmit.machine machine (fun _=>rfl) h hr
  have he:s=owners word flags ((MultiplierWordEmit.record (word b)).reverse++rev) []:=by
    funext j
    cases j with
    | word a=>
      by_cases ha:a=b
      · subst a
        have hq:=congrFun hp MultiplierWordEmit.Bank.word
        change List.map id _=_ at hq
        rw [List.map_id] at hq
        exact hq
      · exact hf _ (by intro k hk;cases k with | word=>exact ha (Bank.word.inj hk) | _=>cases hk)
    | work=>
      have hq:=congrFun hp MultiplierWordEmit.Bank.work
      change List.map id _=_ at hq
      rw [List.map_id] at hq
      exact hq
    | rev=>
      have hq:=congrFun hp MultiplierWordEmit.Bank.rev
      change List.map id _=_ at hq
      rw [List.map_id] at hq
      exact hq
    | _=>exact hf _ (by intro k hk;cases k <;> cases hk)
  rw [he] at ht
  exact ht

set_option linter.unusedSimpArgs false in
theorem flagStep (b:Bool) (word:Bool→List Bool) (flags rev:List Bool) (v:Register):
    TM2.step machine (cfg (some .next) v word (b::flags) rev [])=
      some (cfg (some (.emit b .reverse)) (some b) word flags rev []):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem endStep (word:Bool→List Bool) (rev:List Bool) (v:Register):
    TM2.step machine (cfg (some .next) v word [] rev [])=
      some (cfg (some .reverse) none word [] (false::rev) []):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update]
  funext k;cases k <;> rfl

def records (word:Bool→List Bool) (flags:List Bool):List Bool:=
  flags.flatMap (fun b=>MultiplierWordEmit.record (word b))
theorem collectRun (word:Bool→List Bool) (flags rev:List Bool) (v:Register) (w:ℕ)
    (hw:∀b,(word b).length=w):
    Ticks (TM2.step machine) (flags.length*(2*w+4)+1)
      (cfg (some .next) v word flags rev [])
      (cfg (some .reverse) none word [] (false::(records word flags).reverse++rev) []):=by
  induction flags generalizing rev v with
  | nil=>simpa [records] using ticks_one (endStep word rev v)
  | cons b fs ih=>
    have h1:=ticks_one (flagStep b word fs rev v)
    have h2:=emitRun b word fs rev (some b)
    have h3:=ih ((MultiplierWordEmit.record (word b)).reverse++rev) none
    have ht:=ticks_join (ticks_join h1 h2) h3
    rw [hw] at ht
    have htime:(b::fs).length*(2*w+4)+1=1+(2*w+3)+(fs.length*(2*w+4)+1):=by
      simp only [List.length_cons,Nat.add_mul,one_mul]
      omega
    rw [htime]
    simpa [records,List.reverse_append,List.append_assoc] using ht

set_option linter.unusedSimpArgs false in
theorem reverseStep (word:Bool→List Bool) (x:Bool) (rev out:List Bool) (v:Register):
    TM2.step machine (cfg (some .reverse) v word [] (x::rev) out)=
      some (cfg (some .reverse) (some x) word [] rev (x::out)):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update]
  funext k;cases k <;> rfl

theorem reverseRun (word:Bool→List Bool) (rev out:List Bool) (v:Register):
    Ticks (TM2.step machine) (rev.length+2)
      (cfg (some .reverse) v word [] rev out)
      (cfg none none word [] [] (rev.reverse++out)):=by
  induction rev generalizing out v with
  | nil=>
    have h1:TM2.step machine (cfg (some .reverse) v word [] [] out)=some (cfg (some .done) none word [] [] out):=by simp [TM2.step,TM2.stepAux,machine,go,cfg,owners]
    have h2:TM2.step machine (cfg (some .done) none word [] [] out)=some (cfg none none word [] [] out):=rfl
    simpa using ticks_join (ticks_one h1) (ticks_one h2)
  | cons x rev ih=>
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ticks_join (ticks_one (reverseStep word x rev out v)) (ih (x::out) (some x))

theorem encoded_wire (word:Bool→List Bool) (flags:List Bool) (w:ℕ) (hw:∀b,(word b).length=w):
    Ticks (TM2.step machine) (flags.length*(2*w+4)+1+(records word flags).length+3)
      (cfg (some .next) none word flags [] [])
      (cfg none none word [] [] (records word flags++[false])):=by
  have h1:=collectRun word flags [] none w hw
  simp only [List.append_nil] at h1
  have h2:=reverseRun word (false::(records word flags).reverse) [] none
  simp only [List.reverse_cons,List.length_cons,List.length_reverse,List.reverse_reverse,List.append_nil] at h2
  have h:=ticks_join h1 h2
  exact h
end SharpSparseBases.Algorithm.Binary.PivotFactorWire
