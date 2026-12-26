module
public import SharpSparseBases.AlgorithmMachineLocalOdometer
public import SharpSparseBases.AlgorithmMachineCopyWord
public import SharpSparseBases.AlgorithmMachineFieldEmit
import Mathlib.Tactic
/-! Actual one positive length tuple from the current physical lower
odometer rank banks. The rank tokens are copied and one additional
token is physically pushed; the resulting unary field is emitted.
Physical axes are little-endian, and prepending fields produces
canonical source axis order (last physical axis first). -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LengthTupleEncode
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank (K:ℕ) | rank (i:Fin K) | saved | rev | word | emitRev | emitCount | out
deriving DecidableEq, Repr, Fintype
inductive Phase (K:ℕ) | copy (i:Fin K) (p:CopyWord.Phase) | bump (i:Fin K) | emit (i:Fin K) (p:FieldEmit.Phase)
  | after (i:Fin K) | marker | done deriving DecidableEq, Repr
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
def copySlot {K:ℕ} (i:Fin K):CopyWord.Bank→Bank K
  | .source=>.rank i | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>.word
def copyLayout {K:ℕ} (i:Fin K):Layout CopyWord.Alphabet (@Alphabet K):=
  ⟨⟨copySlot i,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def emitSlot {K:ℕ}:FieldEmit.Bank→Bank K
  | .word=>.word | .rev=>.emitRev | .count=>.emitCount | .out=>.out
def emitLayout (K:ℕ):Layout FieldEmit.Alphabet (@Alphabet K):=
  ⟨⟨emitSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def start (K:ℕ):Phase K:=if h:0<K then .copy ⟨0,h⟩ (.read false) else .marker
def next {K:ℕ} (i:Fin K):Phase K:=if h:i.val+1<K then .copy ⟨i.val+1,h⟩ (.read false) else .marker
def machine {K:ℕ}:Phase K→Stmt K
  | .copy i p=>relocate (copyLayout i) (Phase.copy i) (fun _=>.bump i) (CopyWord.machine p)
  | .bump i=>.push .word (fun _=>false) (.goto fun _=>.emit i .read)
  | .emit i p=>relocate (emitLayout K) (Phase.emit i) (fun _=>.after i) (FieldEmit.machine p)
  | .after i=>.goto fun _=>next i
  | .marker=>.push .out (fun _=>true) (.goto fun _=>.done)
  | .done=>.halt
def owners {K:ℕ} (lo:Fin K→List Bool) (word out:List Bool):Bank K→List Bool
  | .rank i=>lo i | .word=>word | .out=>out | _=>[]
def cfg {K:ℕ} (q:Option (Phase K)) (v:Register) (lo:Fin K→List Bool) (word out:List Bool):Cfg K:=
  ⟨q,v,owners lo word out⟩
theorem stack_calls {K:ℕ} (q:Phase K):stackCalls (machine q)≤3:=by
  cases q with
  | copy i p=>rw [machine,relocate_calls];exact CopyWord.stack_calls p
  | emit i p=>rw [machine,relocate_calls];exact FieldEmit.stack_calls p
  | _=>simp [machine,stackCalls]
theorem liftExact {J P:Type} [DecidableEq J] {K:ℕ}
    (e:Layout (fun _:J=>Bool) (@Alphabet K)) (tag:P→Phase K) (finish:Register→Phase K)
    (child:P→TM2.Stmt (fun _:J=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:J=>Bool) P Register} {v:Register} {s:J→List Bool}
    (h:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank K→List Bool} {q:P}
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
theorem oneAxis {K:ℕ} (i:Fin K) (lo:Fin K→List Bool) (out:List Bool) (v:Register):
    Ticks (TM2.step machine) (6*(lo i).length+14)
      (cfg (some (.copy i (.read false))) v lo [] out)
      (cfg (some (next i)) none lo [] (FieldParse.wire (false::lo i)++out)):=by
  have hc:Ticks (TM2.step machine) (3*(lo i).length+4)
      (cfg (some (.copy i (.read false))) v lo [] out)
      (cfg (some (.bump i)) none lo (lo i) out):=by
    apply liftExact (copyLayout i) (Phase.copy i) (fun _=>.bump i) CopyWord.machine (fun _=>rfl)
      (CopyWord.encoded_forward_copy (lo i) v)
    · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
    · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
    · intro j hj;cases j with | word=>exact (hj .forwardCopy rfl).elim | _=>rfl
  have h1:TM2.step machine (cfg (some (.bump i)) none lo (lo i) out)=
    some (cfg (some (.emit i .read)) none lo (false::lo i) out):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners]
    funext k;cases k <;> rfl
  have he:Ticks (TM2.step machine) (3*(false::lo i).length+5)
      (cfg (some (.emit i .read)) none lo (false::lo i) out)
      (cfg (some (.after i)) none lo [] (FieldParse.wire (false::lo i)++out)):=by
    apply liftExact (emitLayout K) (Phase.emit i) (fun _=>.after i) FieldEmit.machine (fun _=>rfl)
      (FieldEmit.encoded_field (false::lo i) out none)
    · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
    · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
    · intro j hj;cases j with
      | word=>exact (hj .word rfl).elim
      | out=>exact (hj .out rfl).elim
      | _=>rfl
  have h2:TM2.step machine (cfg (some (.after i)) none lo [] (FieldParse.wire (false::lo i)++out))=
    some (cfg (some (next i)) none lo [] (FieldParse.wire (false::lo i)++out)):=rfl
  have H:=ticks_join (ticks_join (ticks_join hc (ticks_one h1)) he) (ticks_one h2)
  convert H using 1; simp; omega

def fields {K:ℕ} (lo:Fin K→List Bool):List (List Bool):=List.ofFn fun i=>FieldParse.wire (false::lo i)
theorem collect {K:ℕ} (i:Fin K) (lo:Fin K→List Bool) (out:List Bool) (U:ℕ) (hU:∀j,(lo j).length≤U) (v:Register):
    ∃n≤(K-i.val)*(6*U+14),Ticks (TM2.step machine) n
      (cfg (some (.copy i (.read false))) v lo [] out)
      (cfg (some .marker) none lo [] (((fields lo).drop i.val).reverse.flatten++out)):=by
  have h1:=oneAxis i lo out v
  have hi:i.val<(fields lo).length:=by simp [fields]
  rw [List.drop_eq_getElem_cons hi,show (fields lo)[i.val]=FieldParse.wire (false::lo i) by simp [fields],
    List.reverse_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
  by_cases h:i.val+1<K
  · have he:next i=.copy ⟨i.val+1,h⟩ (.read false):=by simp [next,h]
    rw [he] at h1
    obtain ⟨n,hn,ht⟩:=collect ⟨i.val+1,h⟩ lo (FieldParse.wire (false::lo i)++out) U hU none
    change n≤(K-(i.val+1))*(6*U+14) at hn
    refine ⟨_,?_,ticks_join h1 ht⟩
    have hE:K-i.val=K-(i.val+1)+1:=by omega
    rw [hE,Nat.add_mul,one_mul]
    have :=hU i
    omega
  · have he:next i=.marker:=by simp [next,h]
    rw [he] at h1
    have hd:(fields lo).drop (i.val+1)=[]:=List.drop_eq_nil_iff.mpr (by simp [fields];omega)
    rw [hd]
    refine ⟨_,?_,by simpa using h1⟩
    have hE:K-i.val=1:=by omega
    rw [hE,one_mul]
    have :=hU i
    omega
termination_by K-i.val
decreasing_by omega

theorem encoded_tuple {K:ℕ} (lo:Fin K→List Bool) (out:List Bool) (U:ℕ) (hU:∀j,(lo j).length≤U):
    ∃n≤K*(6*U+14)+2,Ticks (TM2.step machine) n
      (cfg (some (start K)) none lo [] out)
      (cfg none none lo [] (true::(fields lo).reverse.flatten++out)):=by
  have h0:∃n≤K*(6*U+14),Ticks (TM2.step machine) n
    (cfg (some (start K)) none lo [] out)
    (cfg (some .marker) none lo [] ((fields lo).reverse.flatten++out)):=by
    by_cases hk:0<K
    · obtain ⟨n,hn,h⟩:=collect ⟨0,hk⟩ lo out U hU none
      exact ⟨n,by simpa using hn,by simpa [start,hk] using h⟩
    · have H:K=0:=by omega
      subst K
      exact ⟨0,by simp,by simpa [start,fields] using Ticks.nil (cfg (some (.marker:Phase 0)) none lo [] out)⟩
  obtain ⟨n,hn,h⟩:=h0
  have hm:TM2.step machine (cfg (some .marker) none lo [] ((fields lo).reverse.flatten++out))=
    some (cfg (some .done) none lo [] (true::(fields lo).reverse.flatten++out)):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners]
    funext k;cases k <;> rfl
  have hd:TM2.step machine (cfg (some .done) none lo [] (true::(fields lo).reverse.flatten++out))=
    some (cfg none none lo [] (true::(fields lo).reverse.flatten++out)):=rfl
  exact ⟨n+2,by omega,by simpa [Nat.add_assoc] using ticks_join (ticks_join h (ticks_one hm)) (ticks_one hd)⟩

end SharpSparseBases.Algorithm.Binary.LengthTupleEncode
