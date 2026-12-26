module
public import SharpSparseBases.AlgorithmMachineUnaryTwiceProduct
public import SharpSparseBases.AlgorithmMachineStackLinker
public import SharpSparseBases.AlgorithmMachineCopyWord
public import SharpSparseBases.AlgorithmMachineFieldEmit
import Mathlib.Tactic
/-! Literal finite source l,k,t nested enumeration. For each l=1..r,
the actual unary l row is copied then one token popped to form the k
loop count. k grows from 2; paid twice-product 2*mult*k generates each
t count and t grows from 1. Every actual triplet is serialized in
reverse enumeration order, with l,k,t fields forward within that record.
No supplied triplet list, product, or threshold cap. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ThresholdTriples
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Field | l | k | t deriving DecidableEq, Repr, Fintype
inductive Purpose | kCount | outer | field (f:Field) deriving DecidableEq, Repr, Fintype
inductive Bank | lRem | kRem | tRem | value (f:Field) | mult | prodOuter | prodSaved | saved | rev
  | word | emitCount | emitRev | out deriving DecidableEq, Repr, Fintype
inductive Phase | lNext | kCountPop | kNext | product (p:UnaryTwiceProduct.Phase) | tNext
  | copy (p:Purpose) (q:CopyWord.Phase) | emit (f:Field) (q:FieldEmit.Phase) | marker | tInc
  | clear (f:Field) | kInc | lInc | done deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p
def copySource:Purpose→Bank | .kCount=>.value .l | .outer=>.value .k | .field f=>.value f
def copyDest:Purpose→Bank | .kCount=>.kRem | .outer=>.prodOuter | .field _=>.word
def copySlot (p:Purpose):CopyWord.Bank→Bank | .source=>copySource p | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>copyDest p
def copyLayout (p:Purpose):Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot p,by intro a b h;cases p <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def copyFinish:Purpose→Phase | .kCount=>.kCountPop | .outer=>.product .next | .field f=>.emit f .read
def prodSlot:UnaryTwiceProduct.Bank→Bank | .outer=>.prodOuter | .inner=>.mult | .saved=>.prodSaved | .out=>.tRem
def prodLayout:Layout UnaryTwiceProduct.Alphabet Alphabet:=
  ⟨⟨prodSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def emitSlot:FieldEmit.Bank→Bank | .word=>.word | .rev=>.emitRev | .count=>.emitCount | .out=>.out
def emitLayout:Layout FieldEmit.Alphabet Alphabet:=
  ⟨⟨emitSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def emitFinish:Field→Phase | .t=>.copy (.field .k) (.read false) | .k=>.copy (.field .l) (.read false) | .l=>.marker
def machine:Phase→Stmt
  | .lNext=>.pop .lRem (fun _ b=>b) (.branch Option.isSome (go (.copy .kCount (.read false))) (go .done))
  | .kCountPop=>.pop .kRem (fun _ b=>b) (go .kNext)
  | .kNext=>.pop .kRem (fun _ b=>b) (.branch Option.isSome (go (.copy .outer (.read false))) (go (.clear .k)))
  | .product p=>relocate prodLayout Phase.product (fun _=>.tNext) (UnaryTwiceProduct.machine p)
  | .tNext=>.pop .tRem (fun _ b=>b) (.branch Option.isSome (go (.copy (.field .t) (.read false))) (go (.clear .t)))
  | .copy p q=>relocate (copyLayout p) (Phase.copy p) (fun _=>copyFinish p) (CopyWord.machine q)
  | .emit f q=>relocate emitLayout (Phase.emit f) (fun _=>emitFinish f) (FieldEmit.machine q)
  | .marker=>.push .out (fun _=>true) (go .tInc)
  | .tInc=>.push (.value .t) (fun _=>true) (go .tNext)
  | .clear f=>.pop (.value f) (fun _ b=>b) (.branch Option.isSome (go (.clear f))
      (match f with
       | .t=>.push (.value .t) (fun _=>true) (go .kInc)
       | .k=>.push (.value .k) (fun _=>true) (.push (.value .k) (fun _=>true) (go .lInc))
       | .l=>go .done))
  | .kInc=>.push (.value .k) (fun _=>true) (go .kNext)
  | .lInc=>.push (.value .l) (fun _=>true) (go .lNext)
  | .done=>.halt
def tok (n:ℕ):List Bool:=List.replicate n true
def val (l k t:ℕ):Field→ℕ | .l=>l | .k=>k | .t=>t
def owners (lr kr tr l k t mult prod:ℕ) (word tail:List Bool):Bank→List Bool
  | .lRem=>tok lr | .kRem=>tok kr | .tRem=>tok tr | .value f=>tok (val l k t f)
  | .mult=>tok mult | .prodOuter=>tok prod | .word=>word | .out=>tail | _=>[]
def cfg (pc:Option Phase) (v:Register) (lr kr tr l k t mult prod:ℕ) (word tail:List Bool):Cfg:=
  ⟨pc,v,owners lr kr tr l k t mult prod word tail⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | copy p q=>rw [machine,relocate_calls];exact (CopyWord.stack_calls q).trans (by decide)
  | emit f q=>rw [machine,relocate_calls];exact (FieldEmit.stack_calls q).trans (by decide)
  | product q=>rw [machine,relocate_calls];exact UnaryTwiceProduct.stack_calls q
  | clear f=>cases f <;> decide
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

theorem copyKCount (lr l mult:ℕ) (tail:List Bool) (v:Register):
    Ticks (TM2.step machine) (3*l+4)
      (cfg (some (.copy .kCount (.read false))) v lr 0 0 l 2 1 mult 0 [] tail)
      (cfg (some .kCountPop) none lr l 0 l 2 1 mult 0 [] tail):=by
  have h:=CopyWord.encoded_forward_copy (tok l) v
  simp only [tok,List.length_replicate] at h
  apply liftExact (copyLayout .kCount) (Phase.copy .kCount) (fun _=>.kCountPop) CopyWord.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j <;> first | rfl | exact (hj .forwardCopy rfl).elim

theorem copyOuter (lr kr l k mult:ℕ) (tail:List Bool) (v:Register):
    Ticks (TM2.step machine) (3*k+4)
      (cfg (some (.copy .outer (.read false))) v lr kr 0 l k 1 mult 0 [] tail)
      (cfg (some (.product .next)) none lr kr 0 l k 1 mult k [] tail):=by
  have h:=CopyWord.encoded_forward_copy (tok k) v
  simp only [tok,List.length_replicate] at h
  apply liftExact (copyLayout .outer) (Phase.copy .outer) (fun _=>.product .next) CopyWord.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j <;> first | rfl | exact (hj .forwardCopy rfl).elim

theorem productRun (lr kr l k mult:ℕ) (tail:List Bool):
    Ticks (TM2.step machine) (k*(2*mult+3)+2)
      (cfg (some (.product .next)) none lr kr 0 l k 1 mult k [] tail)
      (cfg (some .tNext) none lr kr (2*k*mult) l k 1 mult 0 [] tail):=by
  apply liftExact prodLayout Phase.product (fun _=>.tNext) UnaryTwiceProduct.machine (fun _=>rfl)
    (UnaryTwiceProduct.encoded_product k mult)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j <;> first | rfl | exact (hj .outer rfl).elim | exact (hj .out rfl).elim

theorem copyField (lr kr tr l k t mult:ℕ) (tail:List Bool) (f:Field) (v:Register):
    Ticks (TM2.step machine) (3*val l k t f+4)
      (cfg (some (.copy (.field f) (.read false))) v lr kr tr l k t mult 0 [] tail)
      (cfg (some (.emit f .read)) none lr kr tr l k t mult 0 (tok (val l k t f)) tail):=by
  have h:=CopyWord.encoded_forward_copy (tok (val l k t f)) v
  simp only [tok,List.length_replicate] at h
  apply liftExact (copyLayout (.field f)) (Phase.copy (.field f)) (fun _=>.emit f .read) CopyWord.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases f <;> cases j <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext j;cases f <;> cases j <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j <;> first | rfl | exact (hj .forwardCopy rfl).elim

theorem emitField (lr kr tr l k t mult:ℕ) (tail:List Bool) (f:Field):
    Ticks (TM2.step machine) (3*val l k t f+5)
      (cfg (some (.emit f .read)) none lr kr tr l k t mult 0 (tok (val l k t f)) tail)
      (cfg (some (emitFinish f)) none lr kr tr l k t mult 0 [] (FieldParse.wire (tok (val l k t f))++tail)):=by
  have h:=FieldEmit.encoded_field (tok (val l k t f)) tail none
  simp only [tok,List.length_replicate] at h
  apply liftExact emitLayout (Phase.emit f) (fun _=>emitFinish f) FieldEmit.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext j;cases j <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j <;> first | rfl | exact (hj .word rfl).elim | exact (hj .out rfl).elim

set_option linter.unusedSimpArgs false in
theorem lStep (lr:ℕ) (l:ℕ) (mult:ℕ) (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some .lNext) v (lr+1) 0 0 l 2 1 mult 0 [] tail)=some (cfg (some (.copy .kCount (.read false))) (some true) lr 0 0 l 2 1 mult 0 [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,val,List.replicate_succ,Function.update]
  funext j;cases j with
  | value f=>cases f <;> rfl
  | _=>rfl
set_option linter.unusedSimpArgs false in
theorem lEnd (l:ℕ) (mult:ℕ) (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some .lNext) v 0 0 0 l 2 1 mult 0 [] tail)=some (cfg (some .done) none 0 0 0 l 2 1 mult 0 [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,val,List.replicate_succ,Function.update]
set_option linter.unusedSimpArgs false in
theorem kCountStep (lr:ℕ) (kr:ℕ) (l:ℕ) (mult:ℕ) (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some .kCountPop) v lr (kr+1) 0 l 2 1 mult 0 [] tail)=some (cfg (some .kNext) (some true) lr kr 0 l 2 1 mult 0 [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,val,List.replicate_succ,Function.update]
  funext j;cases j with
  | value f=>cases f <;> rfl
  | _=>rfl
set_option linter.unusedSimpArgs false in
theorem kStep (lr:ℕ) (kr:ℕ) (l:ℕ) (k:ℕ) (mult:ℕ) (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some .kNext) v lr (kr+1) 0 l k 1 mult 0 [] tail)=some (cfg (some (.copy .outer (.read false))) (some true) lr kr 0 l k 1 mult 0 [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,val,List.replicate_succ,Function.update]
  funext j;cases j with
  | value f=>cases f <;> rfl
  | _=>rfl
set_option linter.unusedSimpArgs false in
theorem kEnd (lr:ℕ) (l:ℕ) (k:ℕ) (mult:ℕ) (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some .kNext) v lr 0 0 l k 1 mult 0 [] tail)=some (cfg (some (.clear .k)) none lr 0 0 l k 1 mult 0 [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,val,List.replicate_succ,Function.update]
set_option linter.unusedSimpArgs false in
theorem tStep (lr:ℕ) (kr:ℕ) (tr:ℕ) (l:ℕ) (k:ℕ) (t:ℕ) (mult:ℕ) (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some .tNext) v lr kr (tr+1) l k t mult 0 [] tail)=some (cfg (some (.copy (.field .t) (.read false))) (some true) lr kr tr l k t mult 0 [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,val,List.replicate_succ,Function.update]
  funext j;cases j with
  | value f=>cases f <;> rfl
  | _=>rfl
set_option linter.unusedSimpArgs false in
theorem tEnd (lr:ℕ) (kr:ℕ) (l:ℕ) (k:ℕ) (t:ℕ) (mult:ℕ) (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some .tNext) v lr kr 0 l k t mult 0 [] tail)=some (cfg (some (.clear .t)) none lr kr 0 l k t mult 0 [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,val,List.replicate_succ,Function.update]
set_option linter.unusedSimpArgs false in
theorem markerStep (lr:ℕ) (kr:ℕ) (tr:ℕ) (l:ℕ) (k:ℕ) (t:ℕ) (mult:ℕ) (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some .marker) v lr kr tr l k t mult 0 [] tail)=some (cfg (some .tInc) v lr kr tr l k t mult 0 [] (true::tail)):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,val,List.replicate_succ,Function.update]
  funext j;cases j with
  | value f=>cases f <;> rfl
  | _=>rfl
set_option linter.unusedSimpArgs false in
theorem tIncStep (lr:ℕ) (kr:ℕ) (tr:ℕ) (l:ℕ) (k:ℕ) (t:ℕ) (mult:ℕ) (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some .tInc) v lr kr tr l k t mult 0 [] tail)=some (cfg (some .tNext) v lr kr tr l k (t+1) mult 0 [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,val,List.replicate_succ,Function.update]
  funext j;cases j with
  | value f=>cases f <;> rfl
  | _=>rfl
set_option linter.unusedSimpArgs false in
theorem kIncStep (lr:ℕ) (kr:ℕ) (l:ℕ) (k:ℕ) (mult:ℕ) (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some .kInc) v lr kr 0 l k 1 mult 0 [] tail)=some (cfg (some .kNext) v lr kr 0 l (k+1) 1 mult 0 [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,val,List.replicate_succ,Function.update]
  funext j;cases j with
  | value f=>cases f <;> rfl
  | _=>rfl
set_option linter.unusedSimpArgs false in
theorem lIncStep (lr:ℕ) (l:ℕ) (mult:ℕ) (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some .lInc) v lr 0 0 l 2 1 mult 0 [] tail)=some (cfg (some .lNext) v lr 0 0 (l+1) 2 1 mult 0 [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,val,List.replicate_succ,Function.update]
  funext j;cases j with
  | value f=>cases f <;> rfl
  | _=>rfl
set_option linter.unusedSimpArgs false in
theorem clearTStep (lr:ℕ) (kr:ℕ) (l:ℕ) (k:ℕ) (t:ℕ) (mult:ℕ) (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some (.clear .t)) v lr kr 0 l k (t+1) mult 0 [] tail)=some (cfg (some (.clear .t)) (some true) lr kr 0 l k t mult 0 [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,val,List.replicate_succ,Function.update]
  funext j;cases j with
  | value f=>cases f <;> rfl
  | _=>rfl
set_option linter.unusedSimpArgs false in
theorem clearTEnd (lr:ℕ) (kr:ℕ) (l:ℕ) (k:ℕ) (mult:ℕ) (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some (.clear .t)) v lr kr 0 l k 0 mult 0 [] tail)=some (cfg (some .kInc) none lr kr 0 l k 1 mult 0 [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,val,List.replicate_succ,Function.update]
  funext j;cases j with
  | value f=>cases f <;> rfl
  | _=>rfl
set_option linter.unusedSimpArgs false in
theorem clearKStep (lr:ℕ) (l:ℕ) (k:ℕ) (mult:ℕ) (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some (.clear .k)) v lr 0 0 l (k+1) 1 mult 0 [] tail)=some (cfg (some (.clear .k)) (some true) lr 0 0 l k 1 mult 0 [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,val,List.replicate_succ,Function.update]
  funext j;cases j with
  | value f=>cases f <;> rfl
  | _=>rfl
set_option linter.unusedSimpArgs false in
theorem clearKEnd (lr:ℕ) (l:ℕ) (mult:ℕ) (tail:List Bool) (v:Register):
    TM2.step machine (cfg (some (.clear .k)) v lr 0 0 l 0 1 mult 0 [] tail)=some (cfg (some .lInc) none lr 0 0 l 2 1 mult 0 [] tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,val,List.replicate_succ,Function.update]
  funext j;cases j with
  | value f=>cases f <;> rfl
  | _=>rfl

def record (l k t:ℕ):List Bool:=true::(FieldParse.wire (tok l)++FieldParse.wire (tok k)++FieldParse.wire (tok t))

theorem emitTriplet (lr kr tr l k t mult:ℕ) (tail:List Bool) (v:Register):
    Ticks (TM2.step machine) (6*(l+k+t)+28)
      (cfg (some (.copy (.field .t) (.read false))) v lr kr tr l k t mult 0 [] tail)
      (cfg (some .tInc) none lr kr tr l k t mult 0 [] (record l k t++tail)):=by
  have h1:=copyField lr kr tr l k t mult tail .t v
  have h2:=emitField lr kr tr l k t mult tail .t
  have h3:=copyField lr kr tr l k t mult (FieldParse.wire (tok t)++tail) .k none
  have h4:=emitField lr kr tr l k t mult (FieldParse.wire (tok t)++tail) .k
  have h5:=copyField lr kr tr l k t mult (FieldParse.wire (tok k)++FieldParse.wire (tok t)++tail) .l none
  have h6:=emitField lr kr tr l k t mult (FieldParse.wire (tok k)++FieldParse.wire (tok t)++tail) .l
  have h7:=ticks_one (markerStep lr kr tr l k t mult (FieldParse.wire (tok l)++FieldParse.wire (tok k)++FieldParse.wire (tok t)++tail) none)
  simp only [val,emitFinish,List.append_assoc] at h1 h2 h3 h4 h5 h6 h7
  have H:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6) h7
  convert H using 1 <;> first | omega | simp [record,List.append_assoc]

theorem clearT (lr kr l k t mult:ℕ) (tail:List Bool) (v:Register):
    Ticks (TM2.step machine) (t+1) (cfg (some (.clear .t)) v lr kr 0 l k t mult 0 [] tail)
      (cfg (some .kInc) none lr kr 0 l k 1 mult 0 [] tail):=by
  induction t generalizing v with
  | zero=>exact ticks_one (clearTEnd lr kr l k mult tail v)
  | succ t ih=>simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (clearTStep lr kr l k t mult tail v)) (ih (some true)))

theorem clearK (lr l k mult:ℕ) (tail:List Bool) (v:Register):
    Ticks (TM2.step machine) (k+1) (cfg (some (.clear .k)) v lr 0 0 l k 1 mult 0 [] tail)
      (cfg (some .lInc) none lr 0 0 l 2 1 mult 0 [] tail):=by
  induction k generalizing v with
  | zero=>exact ticks_one (clearKEnd lr l mult tail v)
  | succ k ih=>simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (clearKStep lr l k mult tail v)) (ih (some true)))

def tCollect (l k:ℕ):ℕ→ℕ→List Bool→List Bool
  | 0,_,tail=>tail
  | n+1,t,tail=>tCollect l k n (t+1) (record l k t++tail)

theorem tLoop (lr kr l k t n mult B:ℕ) (hB:t+n≤B) (tail:List Bool) (v:Register):
    ∃m≤n*(6*(l+k+B)+30)+B+2,Ticks (TM2.step machine) m
      (cfg (some .tNext) v lr kr n l k t mult 0 [] tail)
      (cfg (some .kInc) none lr kr 0 l k 1 mult 0 [] (tCollect l k n t tail)):=by
  induction n generalizing t tail v with
  | zero=>
    have h1:=ticks_one (tEnd lr kr l k t mult tail v)
    have h2:=clearT lr kr l k t mult tail none
    exact ⟨1+(t+1),by omega,ticks_join h1 h2⟩
  | succ n ih=>
    have h1:=ticks_one (tStep lr kr n l k t mult tail v)
    have h2:=emitTriplet lr kr n l k t mult tail (some true)
    have h3:=ticks_one (tIncStep lr kr n l k t mult (record l k t++tail) none)
    obtain ⟨m,hm,h4⟩:=ih (t+1) (by omega) (record l k t++tail) none
    refine ⟨1+(6*(l+k+t)+28)+1+m,?_,ticks_join (ticks_join (ticks_join h1 h2) h3) h4⟩
    rw [Nat.add_mul,one_mul]
    omega

def kCollect (l mult:ℕ):ℕ→ℕ→List Bool→List Bool
  | 0,_,tail=>tail
  | n+1,k,tail=>kCollect l mult n (k+1) (tCollect l k (2*k*mult) 1 tail)

def kClock (L K T:ℕ):ℕ:=1+(3*K+4)+(K*(2*T+3)+2)+(2*K*T*(6*(L+K+2*K*T+1)+30)+(2*K*T+1)+2)+1

theorem kLoop (lr l k n mult K:ℕ) (hK:k+n≤K) (tail:List Bool) (v:Register):
    ∃m≤n*kClock l K mult+K+2,Ticks (TM2.step machine) m
      (cfg (some .kNext) v lr n 0 l k 1 mult 0 [] tail)
      (cfg (some .lInc) none lr 0 0 l 2 1 mult 0 [] (kCollect l mult n k tail)):=by
  induction n generalizing k tail v with
  | zero=>
    have h1:=ticks_one (kEnd lr l k mult tail v)
    have h2:=clearK lr l k mult tail none
    exact ⟨1+(k+1),by omega,ticks_join h1 h2⟩
  | succ n ih=>
    have h1:=ticks_one (kStep lr n l k mult tail v)
    have h2:=copyOuter lr n l k mult tail (some true)
    have h3:=productRun lr n l k mult tail
    let T:=2*k*mult
    obtain ⟨m,hm,h4⟩:=tLoop lr n l k 1 T mult (2*K*mult+1) (by
      have H:=Nat.mul_le_mul_right mult (Nat.mul_le_mul_left 2 (show k≤K by omega));dsimp [T];omega) tail none
    have h5:=ticks_one (kIncStep lr n l k mult (tCollect l k T 1 tail) none)
    obtain ⟨u,hu,h6⟩:=ih (k+1) (by omega) (tCollect l k T 1 tail) none
    refine ⟨1+(3*k+4)+(k*(2*mult+3)+2)+m+1+u,?_,?_⟩
    · have hk:k≤K:=by omega
      have ht:T≤2*K*mult:=Nat.mul_le_mul_right mult (Nat.mul_le_mul_left 2 hk)
      have hprod:=Nat.mul_le_mul_right (2*mult+3) hk
      have hloop:=Nat.mul_le_mul ht (show 6*(l+k+(2*K*mult+1))+30≤6*(l+K+2*K*mult+1)+30 by omega)
      rw [Nat.add_mul,one_mul]
      unfold kClock at hu ⊢
      omega
    · exact ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6


def lCollect (mult:ℕ):ℕ→ℕ→List Bool→List Bool
  | 0,_,tail=>tail
  | n+1,l,tail=>lCollect mult n (l+1) (kCollect l mult (l-1) 2 tail)

def lClock (L mult:ℕ):ℕ:=1+(3*L+4)+1+L*kClock L (L+1) mult+(L+1)+2+1

theorem kClock_mono_l (l L K mult:ℕ) (h:l≤L):kClock l K mult≤kClock L K mult:=by
  have H:=Nat.mul_le_mul_left (2*K*mult) (show 6*(l+K+2*K*mult+1)+30≤6*(L+K+2*K*mult+1)+30 by omega)
  unfold kClock
  omega

theorem lLoop (n l mult L:ℕ) (hl:0<l) (hL:l+n≤L) (tail:List Bool) (v:Register):
    ∃m≤n*lClock L mult+1,Ticks (TM2.step machine) m
      (cfg (some .lNext) v n 0 0 l 2 1 mult 0 [] tail)
      (cfg (some .done) none 0 0 0 (l+n) 2 1 mult 0 [] (lCollect mult n l tail)):=by
  induction n generalizing l tail v with
  | zero=>exact ⟨1,by simp,by simpa [lCollect] using ticks_one (lEnd l mult tail v)⟩
  | succ n ih=>
    have h1:=ticks_one (lStep n l mult tail v)
    have h2:=copyKCount n l mult tail (some true)
    have hl':l=(l-1)+1:=by omega
    have h3:=ticks_one (kCountStep n (l-1) l mult tail none)
    rw [←hl'] at h3
    obtain ⟨m,hm,h4⟩:=kLoop n l 2 (l-1) mult (L+1) (by omega) tail (some true)
    have h5:=ticks_one (lIncStep n l mult (kCollect l mult (l-1) 2 tail) none)
    obtain ⟨t,ht,h6⟩:=ih (l+1) (by omega) (by omega) (kCollect l mult (l-1) 2 tail) none
    refine ⟨1+(3*l+4)+1+m+1+t,?_,?_⟩
    · have H:=Nat.mul_le_mul (show l-1≤L by omega) (kClock_mono_l l L (L+1) mult (by omega))
      rw [Nat.add_mul,one_mul]
      unfold lClock at ht ⊢
      omega
    · simpa [lCollect,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6

def attemptsWire (r mult:ℕ):List Bool:=lCollect mult r 1 [false]

theorem encoded_attempts (r mult:ℕ):
    ∃m≤r*lClock (r+1) mult+2,Ticks (TM2.step machine) m
      (cfg (some .lNext) none r 0 0 1 2 1 mult 0 [] [false])
      (cfg none none 0 0 0 (r+1) 2 1 mult 0 [] (attemptsWire r mult)):=by
  obtain ⟨m,hm,h1⟩:=lLoop r 1 mult (r+1) (by omega) (by omega) [false] none
  have h2:TM2.step machine (cfg (some .done) none 0 0 0 (r+1) 2 1 mult 0 [] (attemptsWire r mult))=
    some (cfg none none 0 0 0 (r+1) 2 1 mult 0 [] (attemptsWire r mult)):=rfl
  rw [show 1+r=r+1 by omega] at h1
  exact ⟨m+1,by omega,ticks_join h1 (ticks_one h2)⟩

end SharpSparseBases.Algorithm.Binary.ThresholdTriples
