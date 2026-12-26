module
public import SharpSparseBases.AlgorithmMachineCompactCopy
import Mathlib.Tactic

/-! Build the actual denominator-one record from a physical fixed-width
zero template, restore the width owner, then emit exactly one copy
per actual unary source term counter. No supplied denominator list. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.OnesWire
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | width | saved | record | count | out | work deriving DecidableEq,Repr,Fintype
inductive Phase | init | zeros | restore | head | copy (p:CompactCopy.Phase) | done | error deriving DecidableEq,Repr,Fintype,Inhabited
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def copySlot:CompactCopy.Bank→Bank
  | .source=>.record | .work=>.work | .out=>.out
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .init=>.pop .width (fun _ x=>x) (.branch Option.isSome
      (.push .saved (fun _=>false) (.push .record (fun _=>true) (.push .record (fun _=>true) (.goto fun _=>.zeros))))
      (.goto fun _=>.error))
  | .zeros=>.pop .width (fun _ x=>x) (.branch Option.isSome
      (.push .saved (fun _=>false) (.push .record (fun _=>false) (.push .record (fun _=>true) (.goto fun _=>.zeros))))
      (.push .record (fun _=>true) (.goto fun _=>.restore)))
  | .restore=>.pop .saved (fun _ x=>x) (.branch Option.isSome (.push .width (fun _=>false) (.goto fun _=>.restore)) (.goto fun _=>.head))
  | .head=>.pop .count (fun _ x=>x) (.goto fun | none=>.done | some _=>.copy .take)
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.head) (CompactCopy.machine p)
  | .done=>.halt
  | .error=>.halt
def owners (w s rec c out:List Bool):Bank→List Bool
  | .width=>w | .saved=>s | .record=>rec | .count=>c | .out=>out | .work=>[]
def cfg (p:Option Phase) (r:Register) (w s rec c out:List Bool):Cfg:=⟨p,r,owners w s rec c out⟩
def oneRecord (w:ℕ):List Bool:=true::(List.replicate (w-1) [true,false]).flatten++[true,true,false]
def wire (w J:ℕ):List Bool:=(List.replicate J (oneRecord w)).flatten++[false]
def input (w J:ℕ):Cfg:=cfg (some .init) none (List.replicate w false) [] [false] (List.replicate J false) [false]
def output (w J:ℕ):Cfg:=cfg none none (List.replicate w false) [] (oneRecord w) [] (wire w J)
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | _=>decide
set_option linter.unusedSimpArgs false in
theorem zeros_run (n s:ℕ) (rec c out:List Bool) (r:Register):
    Ticks (TM2.step machine) (n+1) (cfg (some .zeros) r (List.replicate n false) (List.replicate s false) rec c out)
      (cfg (some .restore) none [] (List.replicate (n+s) false) (true::(List.replicate n [true,false]).flatten++rec) c out) :=by
  induction n generalizing s rec r with
  | zero=>
    apply ticks_one
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
    funext k;cases k <;> rfl
  | succ n ih=>
    have h:TM2.step machine (cfg (some .zeros) r (List.replicate (n+1) false) (List.replicate s false) rec c out)=
        some (cfg (some .zeros) (some false) (List.replicate n false) (List.replicate (s+1) false) (true::false::rec) c out):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update,List.replicate_succ]
      funext k;cases k <;> rfl
    have hh:=Ticks.cons h (ih (s+1) (true::false::rec) (some false))
    have he:(List.replicate n [true,false]).flatten++true::false::rec=
        (List.replicate (n+1) [true,false]).flatten++rec:=by
      rw [List.replicate_succ',List.flatten_append];simp
    simpa [he,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
set_option linter.unusedSimpArgs false in
theorem restore_run (n s:ℕ) (rec c out:List Bool) (r:Register):
    Ticks (TM2.step machine) (s+1)
      (cfg (some .restore) r (List.replicate n false) (List.replicate s false) rec c out)
      (cfg (some .head) none (List.replicate (n+s) false) [] rec c out) :=by
  induction s generalizing n r with
  | zero=>apply ticks_one;simp [machine,TM2.step,TM2.stepAux,cfg,owners]
  | succ s ih=>
    have h:TM2.step machine (cfg (some .restore) r (List.replicate n false) (List.replicate (s+1) false) rec c out)=
        some (cfg (some .restore) (some false) (List.replicate (n+1) false) (List.replicate s false) rec c out):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update,List.replicate_succ]
      funext k;cases k <;> rfl
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons h (ih (n+1) (some false))
theorem build_record (w J:ℕ) (hw:0<w):
    Ticks (TM2.step machine) (2*w+2) (input w J)
      (cfg (some .head) none (List.replicate w false) [] (oneRecord w) (List.replicate J false) [false]) :=by
  let n:=w-1
  have hw':w=n+1:=by omega
  have h₁:TM2.step machine (input w J)=some
      (cfg (some .zeros) (some false) (List.replicate n false) [false] [true,true,false] (List.replicate J false) [false]):=by
    rw [input,hw']
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update,List.replicate_succ]
    funext k;cases k <;> rfl
  have h₂:=zeros_run n 1 [true,true,false] (List.replicate J false) [false] (some false)
  change Ticks _ _ _ (cfg (some .restore) none [] (List.replicate (n+1) false) (oneRecord w) (List.replicate J false) [false]) at h₂
  have h₃:=restore_run 0 (n+1) (oneRecord w) (List.replicate J false) [false] none
  have h:=ticks_join (ticks_join (ticks_one h₁) h₂) h₃
  simp only [Nat.zero_add,hw'] at h ⊢
  convert h using 1;omega
set_option linter.unusedSimpArgs false in
theorem emit_one (w:ℕ) (rec:List Bool) (J:ℕ) (out:List Bool) (r:Register):
    Ticks (TM2.step machine) (2*rec.length+4)
      (cfg (some .head) r (List.replicate w false) [] rec (List.replicate (J+1) false) out)
      (cfg (some .head) none (List.replicate w false) [] rec (List.replicate J false) (rec++out)) :=by
  have h₁:TM2.step machine
      (cfg (some .head) r (List.replicate w false) [] rec (List.replicate (J+1) false) out)=
      some (cfg (some (.copy .take)) (some false) (List.replicate w false) [] rec (List.replicate J false) out):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update,List.replicate_succ]
    funext k;cases k <;> rfl
  have hr:Related copyLayout Phase.copy (fun _=>.head) (CompactCopy.cfg .take (some false) rec [] out)
      (cfg (some (.copy .take)) (some false) (List.replicate w false) [] rec (List.replicate J false) out):=by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners]
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.head) CompactCopy.machine machine (fun _=>rfl)
    (CompactCopy.encoded_copy rec out (some false)) hr
  have he:u=owners (List.replicate w false) [] rec (List.replicate J false) (rec++out):=by
    funext k
    have hv (j:CompactCopy.Bank):u (copySlot j)=CompactCopy.owners rec [] (rec++out) j:=by
      have h:=congrFun hp j;change (u (copySlot j)).map id=_ at h;simpa using h
    cases k with
    | record=>exact hv .source
    | out=>exact hv .out
    | work=>exact hv .work
    | width | saved | count=>apply hf;intro j;cases j <;> simp [copyLayout,copySlot]
  rw [he] at hu
  have h:=ticks_join (ticks_one h₁) hu
  rw [show 1+(2*rec.length+3)=2*rec.length+4 by omega] at h
  exact h
theorem emit_all (w:ℕ) (rec:List Bool) (J:ℕ) (out:List Bool) (r:Register):
    Ticks (TM2.step machine) (J*(2*rec.length+4)+2)
      (cfg (some .head) r (List.replicate w false) [] rec (List.replicate J false) out)
      (cfg none none (List.replicate w false) [] rec [] ((List.replicate J rec).flatten++out)) :=by
  induction J generalizing out r with
  | zero=>
    have h₁:TM2.step machine (cfg (some .head) r (List.replicate w false) [] rec [] out)=
      some (cfg (some .done) none (List.replicate w false) [] rec [] out):=by simp [machine,TM2.step,TM2.stepAux,cfg,owners]
    simp only [Nat.zero_mul,Nat.zero_add,List.replicate_zero,List.flatten_nil,List.nil_append]
    exact Ticks.cons h₁ (ticks_one (by rfl))
  | succ J ih=>
    have h:=ticks_join (emit_one w rec J out r) (ih (rec++out) none)
    have he:(List.replicate J rec).flatten++rec++out=(List.replicate (J+1) rec).flatten++out:=by
      rw [List.replicate_succ',List.flatten_append];simp
    have he':(List.replicate J rec).flatten++(rec++out)=(List.replicate (J+1) rec).flatten++out:=by rw [←List.append_assoc,he]
    rw [he'] at h
    simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
theorem record_length (w:ℕ): (oneRecord w).length=2*(w-1)+4:=by
  unfold oneRecord
  have h : ((List.replicate (w-1) [true,false]).flatten).length=2*(w-1):=by
    rw [List.length_flatten];simp [List.map_replicate,List.sum_replicate,Nat.mul_comm]
  simp [h]
theorem encoded (w J:ℕ) (hw:0<w):
    Ticks (TM2.step machine) (2*w+2+J*(2*(oneRecord w).length+4)+2) (input w J) (output w J) :=by
  simpa [output,wire,Nat.add_assoc] using ticks_join (build_record w J hw) (emit_all w (oneRecord w) J [false] none)
end SharpSparseBases.Algorithm.Binary.OnesWire
