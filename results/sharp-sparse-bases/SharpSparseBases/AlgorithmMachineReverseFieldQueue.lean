module
public import SharpSparseBases.AlgorithmMachineTrialList
public import SharpSparseBases.AlgorithmMachineFieldEmit
import Mathlib.Tactic
/-! Actual reversal of framed list records; each record is physically
parsed and re-emitted onto the destination stack, preserving bit order.
Used to convert the row-score producer's reverse order into stable
increasing row order before threshold selection. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ReverseFieldQueue
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | input | out | count | rev | word | emitCount | emitRev deriving DecidableEq, Repr, Fintype
inductive Phase | next | parse (p:FieldParse.Phase) | emit (p:FieldEmit.Phase) | marker | done deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.next⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def parseSlot:FieldParse.Bank→Bank | .stream=>.input | .count=>.count | .rev=>.rev | .out=>.word
def parseLayout:Layout FieldParse.Alphabet Alphabet:=
  ⟨⟨parseSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def emitSlot:FieldEmit.Bank→Bank | .word=>.word | .rev=>.emitRev | .count=>.emitCount | .out=>.out
def emitLayout:Layout FieldEmit.Alphabet Alphabet:=
  ⟨⟨emitSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .next=>.pop .input (fun _ b=>b) (.goto fun | some true=>.parse (.length false) | _=>.done)
  | .parse p=>relocate parseLayout Phase.parse (fun _=>.emit .read) (FieldParse.machine p)
  | .emit p=>relocate emitLayout Phase.emit (fun _=>.marker) (FieldEmit.machine p)
  | .marker=>.push .out (fun _=>true) (.goto fun _=>.next)
  | .done=>.halt
def owners (input word out:List Bool):Bank→List Bool
  | .input=>input | .word=>word | .out=>out | _=>[]
def cfg (p:Option Phase) (v:Register) (input word out:List Bool):Cfg:=⟨p,v,owners input word out⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | parse p=>rw [machine,relocate_calls];exact (FieldParse.stack_calls p).trans (by decide)
  | emit p=>rw [machine,relocate_calls];exact FieldEmit.stack_calls p
  | _=>decide
theorem liftExact {K P:Type} [DecidableEq K]
    (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:K=>Bool) P Register} {v:Register} {s:K→List Bool}
    (h:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step machine) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child machine code h ha
  have H:t=b:=by
    funext j
    by_cases hj:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hj
      have e1:=congrFun he k
      have e2:=congrFun hb k
      have hmap:(t (e.slot k)).map (e.symbols k).symm=(b (e.slot k)).map (e.symbols k).symm:=e1.trans e2.symm
      have H:=congrArg (List.map (e.symbols k)) hmap
      simpa [List.map_map,Function.comp_def] using H
    · have hw:∀k,j≠e.slot k:=fun k hk=>hj ⟨k,hk⟩
      exact (hframe j hw).trans (hf j hw).symm
  rw [H] at ht
  exact ht

set_option linter.unusedSimpArgs false in
theorem nextStep (xs tail:List Bool) (v:Register):
    TM2.step machine (cfg (some .next) v (true::xs) [] tail)=some (cfg (some (.parse (.length false))) (some true) xs [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl

theorem parseRun (word xs tail:List Bool):
    Ticks (TM2.step machine) (4*word.length+4)
      (cfg (some (.parse (.length false))) (some true) (FieldParse.wire word++xs) [] tail)
      (cfg (some (.emit .read)) none xs word tail):=by
  apply liftExact parseLayout Phase.parse (fun _=>.emit .read) FieldParse.machine (fun _=>rfl)
    (FieldParse.encoded_forward_field word xs (some true))
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j <;> first | rfl | exact (hj .stream rfl).elim | exact (hj .out rfl).elim

theorem emitRun (word xs tail:List Bool):
    Ticks (TM2.step machine) (3*word.length+5)
      (cfg (some (.emit .read)) none xs word tail)
      (cfg (some .marker) none xs [] (FieldParse.wire word++tail)):=by
  apply liftExact emitLayout Phase.emit (fun _=>.marker) FieldEmit.machine (fun _=>rfl)
    (FieldEmit.encoded_field word tail none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j <;> first | rfl | exact (hj .word rfl).elim | exact (hj .out rfl).elim

set_option linter.unusedSimpArgs false in
theorem markerStep (xs tail:List Bool):
    TM2.step machine (cfg (some .marker) none xs [] tail)=some (cfg (some .next) none xs [] (true::tail)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl

theorem oneField (word xs tail:List Bool) (v:Register):
    Ticks (TM2.step machine) (7*word.length+11)
      (cfg (some .next) v (true::(FieldParse.wire word++xs)) [] tail)
      (cfg (some .next) none xs [] (true::(FieldParse.wire word++tail))):=by
  have h1:=ticks_one (nextStep (FieldParse.wire word++xs) tail v)
  have h2:=parseRun word xs tail
  have h3:=emitRun word xs tail
  have h4:=ticks_one (markerStep xs (FieldParse.wire word++tail))
  convert ticks_join (ticks_join (ticks_join h1 h2) h3) h4 using 1;omega

def pushed (xs:List (List Bool)) (tail:List Bool):List Bool:=
  xs.reverse.flatMap (fun word=>true::FieldParse.wire word)++tail

theorem allFields (xs:List (List Bool)) (tail:List Bool) (v:Register):
    Ticks (TM2.step machine) ((xs.map (fun x=>7*x.length+11)).sum)
      (cfg (some .next) v (TrialList.queueWire xs) [] tail)
      (cfg (some .next) (if xs=[] then v else none) [false] [] (pushed xs tail)):=by
  induction xs generalizing tail v with
  | nil=>exact .nil _
  | cons word xs ih=>
    have h1:=oneField word (TrialList.queueWire xs) tail v
    have h2:=ih (true::(FieldParse.wire word++tail)) none
    simpa [pushed,TrialList.queueWire,List.reverse_cons,List.flatMap_append,List.append_assoc] using ticks_join h1 h2

theorem endStep (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some .next) v [false] [] tail)=some (cfg (some .done) (some false) [] [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners]
  funext k;cases k <;> rfl

theorem pushed_queue (xs:List (List Bool)):pushed xs [false]=TrialList.queueWire xs.reverse:=by
  unfold pushed
  generalize xs.reverse=ys
  induction ys with
  | nil=>rfl
  | cons x xs ih=>simp [TrialList.queueWire,ih,List.append_assoc]

theorem encoded_reverse (xs:List (List Bool)):
    Ticks (TM2.step machine) ((xs.map (fun x=>7*x.length+11)).sum+2)
      (cfg (some .next) none (TrialList.queueWire xs) [] [false])
      (cfg none (some false) [] [] (TrialList.queueWire xs.reverse)):=by
  have h1:=allFields xs [false] none
  simp only [ite_self,pushed_queue] at h1
  have h2:=ticks_one (endStep (TrialList.queueWire xs.reverse) none)
  have h3:TM2.step machine (cfg (some .done) (some false) [] [] (TrialList.queueWire xs.reverse))=
    some (cfg none (some false) [] [] (TrialList.queueWire xs.reverse)):=rfl
  simpa [Nat.add_assoc] using ticks_join (ticks_join h1 h2) (ticks_one h3)

end SharpSparseBases.Algorithm.Binary.ReverseFieldQueue
