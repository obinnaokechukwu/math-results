module
public import SharpSparseBases.AlgorithmMachineCopyWord
public import SharpSparseBases.AlgorithmMachineFieldEmit
public import SharpSparseBases.AlgorithmMachineTrialList
import Mathlib.Tactic
/-! Actual source parameter enumeration from an owned unary loop count.
Each successive integer is physically copied and serialized into one
framed list record. The reverse list is deliberate: downstream stack
consumers reverse it or prepend their computed results. This supports
v=0,...,r, k=1,...,N, threshold and pivot s loops without supplied
integer records. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UnaryRange
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | remaining | current | saved | rev | word | emitRev | emitCount | out deriving DecidableEq, Repr, Fintype
inductive Phase | next | copy (p:CopyWord.Phase) | emit (p:FieldEmit.Phase) | marker | incr | done deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.next⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def copySlot:CopyWord.Bank→Bank | .source=>.current | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>.word
def copyLayout:Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def emitSlot:FieldEmit.Bank→Bank | .word=>.word | .rev=>.emitRev | .count=>.emitCount | .out=>.out
def emitLayout:Layout FieldEmit.Alphabet Alphabet:=
  ⟨⟨emitSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .next=>.pop .remaining (fun _ b=>b) (.goto fun | some _=>.copy (.read false) | none=>.done)
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.emit .read) (CopyWord.machine p)
  | .emit p=>relocate emitLayout Phase.emit (fun _=>.marker) (FieldEmit.machine p)
  | .marker=>.push .out (fun _=>true) (go .incr)
  | .incr=>.push .current (fun _=>true) (go .next)
  | .done=>.halt
def tok (n:ℕ):List Bool:=List.replicate n true
def owners (n a:ℕ) (word tail:List Bool):Bank→List Bool
  | .remaining=>tok n | .current=>tok a | .word=>word | .out=>tail | _=>[]
def cfg (p:Option Phase) (v:Register) (n a:ℕ) (word tail:List Bool):Cfg:=⟨p,v,owners n a word tail⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact CopyWord.stack_calls p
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
theorem nextStep (n a:ℕ) (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some .next) v (n+1) a [] tail)=
      some (cfg (some (.copy (.read false))) (some true) n a [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,List.replicate_succ,Function.update]
  funext k;cases k <;> rfl

theorem copyRun (n a:ℕ) (tail:List Bool):
    Ticks (TM2.step machine) (3*a+4)
      (cfg (some (.copy (.read false))) (some true) n a [] tail)
      (cfg (some (.emit .read)) none n a (tok a) tail):=by
  have h:=CopyWord.encoded_forward_copy (tok a) (some true)
  simp [tok] at h
  apply liftExact copyLayout Phase.copy (fun _=>.emit .read) CopyWord.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j <;> first | rfl | exact (hj .forwardCopy rfl).elim

theorem emitRun (n a:ℕ) (tail:List Bool):
    Ticks (TM2.step machine) (3*a+5)
      (cfg (some (.emit .read)) none n a (tok a) tail)
      (cfg (some .marker) none n a [] (FieldParse.wire (tok a)++tail)):=by
  have h:=FieldEmit.encoded_field (tok a) tail none
  simp only [tok,List.length_replicate] at h
  apply liftExact emitLayout Phase.emit (fun _=>.marker) FieldEmit.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j <;> first | rfl | exact (hj .word rfl).elim | exact (hj .out rfl).elim

set_option linter.unusedSimpArgs false in
theorem markerStep (n a:ℕ) (tail:List Bool):
    TM2.step machine (cfg (some .marker) none n a [] tail)=
      some (cfg (some .incr) none n a [] (true::tail)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem incrStep (n a:ℕ) (tail:List Bool):
    TM2.step machine (cfg (some .incr) none n a [] tail)=
      some (cfg (some .next) none n (a+1) [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,List.replicate_succ,go,Function.update]
  funext k;cases k <;> rfl
def push (a:ℕ) (tail:List Bool):List Bool:=true::(FieldParse.wire (tok a)++tail)

theorem oneRange (n a:ℕ) (tail:List Bool) (v:Register):
    Ticks (TM2.step machine) (6*a+12)
      (cfg (some .next) v (n+1) a [] tail)
      (cfg (some .next) none n (a+1) [] (push a tail)):=by
  have h1:=ticks_one (nextStep n a tail v)
  have h2:=copyRun n a tail
  have h3:=emitRun n a tail
  have h4:=ticks_one (markerStep n a (FieldParse.wire (tok a)++tail))
  have h5:=ticks_one (incrStep n a (push a tail))
  convert ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5 using 1; omega

def collect (a:ℕ):ℕ→List Bool→List Bool
  | 0,tail=>tail
  | n+1,tail=>collect (a+1) n (push a tail)

theorem collectRun (n a B:ℕ) (hB:a+n≤B) (tail:List Bool) (v:Register):
    ∃t≤n*(6*B+12),Ticks (TM2.step machine) t
      (cfg (some .next) v n a [] tail)
      (cfg (some .next) (if n=0 then v else none) 0 (a+n) [] (collect a n tail)):=by
  induction n generalizing a tail v with
  | zero=>exact ⟨0,by simp,by simpa [collect] using (Ticks.nil (cfg (some .next) v 0 a [] tail))⟩
  | succ n ih=>
    have h1:=oneRange n a tail v
    obtain ⟨t,ht,h2⟩:=ih (a+1) (by omega) (push a tail) none
    simp at h2
    refine ⟨6*a+12+t,?_,?_⟩
    · rw [Nat.add_mul,one_mul];omega
    · simpa [collect,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join h1 h2

theorem collect_eq (n a:ℕ) (tail:List Bool):
    collect a n tail=((List.range' a n).map tok).foldl (fun acc word=>true::(FieldParse.wire word++acc)) tail:=by
  induction n generalizing a tail with
  | zero=>rfl
  | succ n ih=>rw [collect,List.range'_succ,List.map_cons,List.foldl_cons,ih];rfl


theorem queue_fold (xs:List (List Bool)) (tail:List Bool):
    xs.foldl (fun acc word=>true::(FieldParse.wire word++acc)) tail=
      (xs.reverse.flatMap (fun x=>true::FieldParse.wire x))++tail:=by
  induction xs generalizing tail with
  | nil=>rfl
  | cons x xs ih=>simp [List.foldl_cons,ih,List.reverse_cons,List.flatMap_append,List.append_assoc]

theorem collect_wire (n a:ℕ):
    collect a n [false]=TrialList.queueWire (((List.range' a n).map tok).reverse):=by
  rw [collect_eq,queue_fold]
  generalize ((List.range' a n).map tok).reverse=xs
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [TrialList.queueWire,ih,List.append_assoc]

set_option linter.unusedSimpArgs false in
theorem endStep (a:ℕ) (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some .next) v 0 a [] tail)=
      some (cfg (some .done) none 0 a [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,Function.update]

theorem encoded_range (n a:ℕ):
    ∃t≤n*(6*(a+n)+12)+2,Ticks (TM2.step machine) t
      (cfg (some .next) none n a [] [false])
      (cfg none none 0 (a+n) [] (TrialList.queueWire (((List.range' a n).map tok).reverse))):=by
  obtain ⟨t,ht,h1⟩:=collectRun n a (a+n) (by rfl) [false] none
  simp only [ite_self,collect_wire] at h1
  have h2:=ticks_one (endStep (a+n) (TrialList.queueWire (((List.range' a n).map tok).reverse)) none)
  have h3:TM2.step machine (cfg (some .done) none 0 (a+n) [] (TrialList.queueWire (((List.range' a n).map tok).reverse)))=
    some (cfg none none 0 (a+n) [] (TrialList.queueWire (((List.range' a n).map tok).reverse))):=rfl
  exact ⟨t+2,by omega,by simpa [Nat.add_assoc] using ticks_join (ticks_join h1 h2) (ticks_one h3)⟩

end SharpSparseBases.Algorithm.Binary.UnaryRange
