module
public import SharpSparseBases.AlgorithmMachinePivotFilterMarks
import Mathlib.Tactic
/-! One false factor selector per actual framed column record, with paid
field parsing and physical discard. Used to compute the literal
denominator power s^(remaining columns), not a supplied length. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotQueueZeroFlags
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | parse (b:FieldParse.Bank) | flags deriving DecidableEq, Repr, Fintype
inductive Phase | next | parse (p:FieldParse.Phase) | clear | push | done deriving DecidableEq, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def layout:Layout FieldParse.Alphabet Alphabet:=⟨⟨Bank.parse,fun _ _ h=>Bank.parse.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .next=>.pop (.parse .stream) (fun _ b=>b) (.branch (fun b=>b.getD false)
      (.goto fun _=>.parse (.length false)) (.load (fun _=>none) (.goto fun _=>.done)))
  | .parse p=>relocate layout Phase.parse (fun _=>.clear) (FieldParse.machine p)
  | .clear=>.pop (.parse .out) (fun _ b=>b) (.branch Option.isSome (.goto fun _=>.clear) (.goto fun _=>.push))
  | .push=>.push .flags (fun _=>false) (.goto fun _=>.next)
  | .done=>.halt
def owners (stream word flags:List Bool):Bank→List Bool
  | .parse b=>FieldParse.owners stream [] [] word b | .flags=>flags
def cfg (p:Option Phase) (v:Register) (stream word flags:List Bool):Cfg:=⟨p,v,owners stream word flags⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by
  cases p with
  | parse p=>rw [machine,relocate_calls];exact FieldParse.stack_calls p
  | _=>decide

theorem parseRun (word tail flags:List Bool):
    Ticks (TM2.step machine) (4*word.length+4)
      (cfg (some (.parse (.length false))) (some true) (FieldParse.wire word++tail) [] flags)
      (cfg (some .clear) none tail word flags):=by
  have h:=FieldParse.encoded_forward_field word tail (some true)
  have ha:Related layout Phase.parse (fun _=>.clear)
    (FieldParse.cfg (some (.length false)) (some true) (FieldParse.wire word++tail) [] [] [])
    (cfg (some (.parse (.length false))) (some true) (FieldParse.wire word++tail) [] flags):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];rfl
  obtain ⟨s,ht,hp,hf⟩:=halt_to_next layout Phase.parse (fun _=>.clear) FieldParse.machine machine (fun _=>rfl) h ha
  have he:s=owners tail word flags:=by
    funext b;cases b with
    | parse b=>have H:=congrFun hp b;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | flags=>exact hf _ (by intro b h;cases h)
  rw [he] at ht;exact ht

set_option linter.unusedSimpArgs false in
theorem clearRun (word tail flags:List Bool) (v:Register):
    Ticks (TM2.step machine) (word.length+2)
      (cfg (some .clear) v tail word flags)
      (cfg (some .next) none tail [] (false::flags)):=by
  induction word generalizing v with
  | nil=>
    have h1:TM2.step machine (cfg (some .clear) v tail [] flags)=some (cfg (some .push) none tail [] flags):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,FieldParse.owners]
    have h2:TM2.step machine (cfg (some .push) none tail [] flags)=some (cfg (some .next) none tail [] (false::flags)):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update];funext b;cases b <;> rfl
    simpa using ticks_join (ticks_one h1) (ticks_one h2)
  | cons b word ih=>
    have h:TM2.step machine (cfg (some .clear) v tail (b::word) flags)=some (cfg (some .clear) (some b) tail word flags):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,FieldParse.owners,Function.update]
      funext k;cases k with | parse x=>cases x <;> rfl | _=>rfl
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one h) (ih (some b))

set_option linter.unusedSimpArgs false in
theorem collect (ws:List (List Bool)) (flags:List Bool) (U:ℕ) (v:Register) (hU:∀x∈ws,x.length≤U):
    ∃n≤ws.length*(5*U+7)+2,Ticks (TM2.step machine) n
      (cfg (some .next) v (TrialList.queueWire ws) [] flags)
      (cfg none none [] [] (List.replicate ws.length false++flags)):=by
  induction ws generalizing flags v with
  | nil=>
    have h1:TM2.step machine (cfg (some .next) v [false] [] flags)=some (cfg (some .done) none [] [] flags):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,FieldParse.owners,Function.update]
      funext k;cases k with | parse b=>cases b <;> rfl | _=>rfl
    have h2:TM2.step machine (cfg (some .done) none [] [] flags)=some (cfg none none [] [] flags):=rfl
    exact ⟨2,by simp,by simpa [TrialList.queueWire] using ticks_join (ticks_one h1) (ticks_one h2)⟩
  | cons x ws ih=>
    have h1:TM2.step machine (cfg (some .next) v (TrialList.queueWire (x::ws)) [] flags)=
      some (cfg (some (.parse (.length false))) (some true) (FieldParse.wire x++TrialList.queueWire ws) [] flags):=by
      simp [TrialList.queueWire,TM2.step,TM2.stepAux,machine,cfg,owners,FieldParse.owners,Function.update,List.cons_append]
      funext k;cases k with | parse b=>cases b <;> rfl | _=>rfl
    have h2:=parseRun x (TrialList.queueWire ws) flags
    have h3:=clearRun x (TrialList.queueWire ws) flags none
    obtain ⟨n,hn,h4⟩:=ih (false::flags) none (fun z hz=>hU z (by simp [hz]))
    refine ⟨1+(4*x.length+4)+(x.length+2)+n,?_,?_⟩
    · rw [List.length_cons,Nat.add_mul,one_mul];have:=hU x (by simp);omega
    · have H:=ticks_join (ticks_join (ticks_join (ticks_one h1) h2) h3) h4
      have he:List.replicate ws.length false++false::flags=List.replicate (ws.length+1) false++flags:=by
        rw [List.replicate_add];simp [List.append_assoc]
      rw [he] at H
      exact H
end SharpSparseBases.Algorithm.Binary.PivotQueueZeroFlags
