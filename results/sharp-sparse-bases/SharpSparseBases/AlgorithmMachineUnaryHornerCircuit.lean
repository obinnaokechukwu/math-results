module
public import SharpSparseBases.AlgorithmMachineUnaryHornerGate
import Mathlib.Tactic

/-! Static finite unary Horner circuits. Each instruction writes a
distinct empty register; its physical operand copies are fully retired
before the next instruction. All intermediate numbers remain actual
unary words, not externally prepared width/price values. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UnaryHornerCircuit
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
structure Gate (S:ℕ) where
 route:Fin 3→Fin S
 dst:Fin S
abbrev Bank:=UnaryHornerGate.Bank
abbrev Alphabet {S:ℕ}:Bank S→Type:=UnaryHornerGate.Alphabet
abbrev Register:=Option Bool
inductive Phase (L:ℕ) | gate (i:Fin L) (p:UnaryHornerGate.Phase) | done deriving DecidableEq,Fintype
abbrev Stmt (S L:ℕ):=TM2.Stmt (@Alphabet S) (Phase L) Register
abbrev Cfg (S L:ℕ):=TM2.Cfg (@Alphabet S) (Phase L) Register
def next {L:ℕ} (i:Fin L):Phase L:=if h:i.val+1<L then .gate ⟨i.val+1,h⟩ UnaryHornerGate.start else .done
def start (L:ℕ):Phase L:=if h:0<L then .gate ⟨0,h⟩ UnaryHornerGate.start else .done
def machine {S L:ℕ} (g:Fin L→Gate S):Phase L→Stmt S L
 | .gate i p=>relocate (UnaryHornerGate.sameLayout S) (.gate i) (fun _=>next i) (UnaryHornerGate.machine (g i).route (g i).dst p)
 | .done=>.halt
def cfg {S L:ℕ} (p:Option (Phase L)) (v:Fin S→ℕ):Cfg S L:=
  ⟨p,none,FiniteFanout.owners (fun _=>[]) (UnaryHornerGate.words v)⟩
def update {S:ℕ} (g:Gate S) (v:Fin S→ℕ):Fin S→ℕ:=Function.update v g.dst (UnaryHornerGate.result g.route v)
theorem gate_run {S L:ℕ} (g:Fin L→Gate S) (i:Fin L) (v:Fin S→ℕ) (hz:v (g i).dst=0):
    Ticks (TM2.step (machine g)) (UnaryHornerGate.price (g i).route v)
      (cfg (some (.gate i UnaryHornerGate.start)) v) (cfg (some (next i)) (update (g i) v)):=by
  have h:=UnaryHornerGate.encoded (g i).route (g i).dst v hz
  have hr:Related (UnaryHornerGate.sameLayout S) (Phase.gate i) (fun _=>next i)
    (UnaryHornerGate.cfg (some UnaryHornerGate.start) (UnaryHornerGate.words v) (fun _=>[]))
    (cfg (some (.gate i UnaryHornerGate.start)) v):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change (FiniteFanout.owners _ _ b).map id=_;simp [UnaryHornerGate.cfg]
  obtain ⟨s,ht,hp,_⟩:=halt_to_next (UnaryHornerGate.sameLayout S) (Phase.gate i) (fun _=>next i)
    (UnaryHornerGate.machine (g i).route (g i).dst) (machine g) (fun _=>rfl) h hr
  have he:s=FiniteFanout.owners (fun _=>[]) (UnaryHornerGate.words (update (g i) v)):=by
    funext b;have e:=congrFun hp b;change (s b).map id=_ at e;rw [List.map_id] at e;exact e
  rw [he] at ht;exact ht
def evalFrom {S L:ℕ} (g:Fin L→Gate S) (i:ℕ) (v:Fin S→ℕ):Fin S→ℕ:=
  if h:i<L then evalFrom g (i+1) (update (g ⟨i,h⟩) v) else v
termination_by L-i
def priceFrom {S L:ℕ} (g:Fin L→Gate S) (i:ℕ) (v:Fin S→ℕ):ℕ:=
  if h:i<L then UnaryHornerGate.price (g ⟨i,h⟩).route v+
    priceFrom g (i+1) (update (g ⟨i,h⟩) v) else 1
termination_by L-i
def freshFrom {S L:ℕ} (g:Fin L→Gate S) (i:ℕ) (v:Fin S→ℕ):Prop:=
  ∀ j:Fin L,i≤j.val→v (g j).dst=0
def entry {L:ℕ} (i:ℕ):Phase L:=if h:i<L then .gate ⟨i,h⟩ UnaryHornerGate.start else .done
theorem encoded_from {S L:ℕ} (g:Fin L→Gate S) (i:ℕ) (v:Fin S→ℕ)
    (hf:freshFrom g i v) (hinj:Function.Injective (fun j=>(g j).dst)):
    Ticks (TM2.step (machine g)) (priceFrom g i v) (cfg (some (entry i)) v) (cfg none (evalFrom g i v)):=by
  by_cases hi:i<L
  · rw [entry,dite_eq_left hi,priceFrom,dite_eq_left hi,evalFrom,dite_eq_left hi]
    let j:Fin L:=⟨i,hi⟩
    let u:=update (g j) v
    have h₀:=gate_run g j v (hf j (by rfl))
    have hnf:freshFrom g (i+1) u:=by
      intro q hq
      have hne:(g q).dst≠(g j).dst:=fun e=>by
        have eq:=congrArg Fin.val (hinj e)
        change q.val=i at eq;omega
      exact (Function.update_of_ne hne _ _).trans (hf q (by omega))
    have he:next j=entry (L:=L) (i+1):=rfl
    rw [he] at h₀
    exact ticks_join h₀ (encoded_from g (i+1) u hnf hinj)
  · rw [entry,dite_eq_right hi,priceFrom,dite_eq_right hi,evalFrom,dite_eq_right hi]
    exact ticks_one rfl
termination_by L-i
end SharpSparseBases.Algorithm.Binary.UnaryHornerCircuit
