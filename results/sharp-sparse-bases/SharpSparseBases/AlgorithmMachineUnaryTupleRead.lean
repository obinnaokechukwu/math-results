module
public import SharpSparseBases.AlgorithmMachineUnaryTupleEmit
import Mathlib.Tactic

/-! Decode one actual fixed-arity descriptor tuple record. Each unary
field consumes both real delimiters and every rank token, leaving
the actual rank in its own physical bank; the raw stream tail is
preserved. No atomic record or supplied index tuple. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UnaryTupleRead
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank (K:ℕ) | stream | rank (i:Fin K) deriving DecidableEq,Repr,Fintype
inductive Phase (K:ℕ) | first (i:Fin K) | body (i:Fin K) | done | error deriving DecidableEq,Repr,Fintype,Inhabited
abbrev Alphabet {K:ℕ} (_:Bank K):=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
def start (K:ℕ):Phase K:=if h:0<K then .first ⟨0,h⟩ else .done
def next {K:ℕ} (i:Fin K):Phase K:=if h:i.val+1<K then .first ⟨i.val+1,h⟩ else .done
def machine {K:ℕ}:Phase K→Stmt K
  | .first i=>.pop .stream (fun _ x=>x) (.goto fun | some true=>.body i | _=>.error)
  | .body i=>.pop .stream (fun _ x=>x) (.branch (fun x=>x==some false)
      (.push (.rank i) (fun _=>false) (.goto fun _=>.body i))
      (.goto fun | some true=>next i | _=>.error))
  | .done=>.load (fun _=>none) .halt
  | .error=>.halt
def owners {K:ℕ} (r:Fin K→List Bool) (stream:List Bool):Bank K→List Bool
  | .stream=>stream | .rank i=>r i
def cfg {K:ℕ} (p:Option (Phase K)) (v:Register) (r:Fin K→List Bool) (stream:List Bool):Cfg K:=⟨p,v,owners r stream⟩
def wire {K:ℕ} (x:Fin K→ℕ):List Bool:=(List.ofFn fun i=>UnaryTupleEmit.field (List.replicate (x i) false)).flatten
theorem stack_calls {K:ℕ} (p:Phase K):stackCalls (machine p)≤2:=by cases p <;> simp [machine,stackCalls]
set_option linter.unusedSimpArgs false in
theorem read_body {K:ℕ} (i:Fin K) (r:Fin K→List Bool) (n:ℕ) (tail:List Bool) (v:Register):
    Ticks (TM2.step machine) (n+1)
      (cfg (some (.body i)) v r (List.replicate n false++true::tail))
      (cfg (some (next i)) (some true) (Function.update r i (List.replicate n false++r i)) tail) :=by
  induction n generalizing r v with
  | zero=>
    apply ticks_one
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
    funext k;cases k with
    | stream=>rfl
    | rank j=>by_cases hj:j=i <;> simp [hj,owners,Function.update]
  | succ n ih=>
    have h:TM2.step machine (cfg (some (.body i)) v r (List.replicate (n+1) false++true::tail))=
      some (cfg (some (.body i)) (some false) (Function.update r i (false::r i)) (List.replicate n false++true::tail)):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update,List.replicate_succ]
      funext k;cases k with
      | stream=>rfl
      | rank j=>by_cases hj:j=i <;> simp [hj,owners,Function.update]
    have h' := ih (Function.update r i (false::r i)) (some false)
    have he:Function.update (Function.update r i (false::r i)) i
        (List.replicate n false++Function.update r i (false::r i) i)=
          Function.update r i (List.replicate (n+1) false++r i):=by
      simp [List.replicate_succ',List.append_assoc]
    rw [he] at h'
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons h h'
set_option linter.unusedSimpArgs false in
theorem read_field {K:ℕ} (i:Fin K) (r:Fin K→List Bool) (n:ℕ) (tail:List Bool) (v:Register):
    Ticks (TM2.step machine) (n+2)
      (cfg (some (.first i)) v r (UnaryTupleEmit.field (List.replicate n false)++tail))
      (cfg (some (next i)) (some true) (Function.update r i (List.replicate n false++r i)) tail) :=by
  have h:TM2.step machine (cfg (some (.first i)) v r (UnaryTupleEmit.field (List.replicate n false)++tail))=
      some (cfg (some (.body i)) (some true) r (List.replicate n false++true::tail)):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,UnaryTupleEmit.field,List.append_assoc,Function.update]
    funext k;cases k <;> rfl
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons h (read_body i r n tail (some true))
theorem from_rank {K:ℕ} (i:Fin K) (r:Fin K→List Bool) (x:Fin K→ℕ) (tail:List Bool) (v:Register)
    (U:ℕ) (hU:∀j,x j≤U):
    ∃ n≤(K-i.val)*(U+2)+1,Ticks (TM2.step machine) n
      (cfg (some (.first i)) v r (((List.ofFn fun j=>UnaryTupleEmit.field (List.replicate (x j) false)).drop i.val).flatten++tail))
      (cfg none none (fun j=>if i.val≤j.val then List.replicate (x j) false++r j else r j) tail) :=by
  have hi:i.val<(List.ofFn fun j=>UnaryTupleEmit.field (List.replicate (x j) false)).length:=by simp
  have he:=List.drop_eq_getElem_cons hi
  rw [List.getElem_ofFn] at he
  let rest:=((List.ofFn fun j=>UnaryTupleEmit.field (List.replicate (x j) false)).drop (i.val+1)).flatten++tail
  let r':=Function.update r i (List.replicate (x i) false++r i)
  have h:=read_field i r (x i) rest v
  by_cases hj:i.val+1<K
  · have hn:next i=.first ⟨i.val+1,hj⟩:=by simp [next,hj]
    rw [hn] at h
    obtain ⟨n,hn',hr⟩:=from_rank ⟨i.val+1,hj⟩ r' x tail (some true) U hU
    have hres:(fun j:Fin K=>if i.val+1≤j.val then List.replicate (x j) false++r' j else r' j)=
      fun j=>if i.val≤j.val then List.replicate (x j) false++r j else r j:=by
      funext j;by_cases hh:j=i
      · subst j;simp [r']
      · have hne:j.val≠i.val:=fun h=>hh (Fin.ext h)
        have hle:i.val+1≤j.val↔i.val≤j.val:=by omega
        simp [r',hh,hle]
    rw [hres] at hr
    refine ⟨x i+2+n,?_,?_⟩
    · have hxi:=hU i
      change n≤(K-(i.val+1))*(U+2)+1 at hn'
      rw [show K-i.val=K-(i.val+1)+1 by omega,Nat.add_mul,one_mul]
      omega
    · rw [he,List.flatten_cons,List.append_assoc]; exact ticks_join h hr
  · have hn:next i=.done:=by simp [next,hj]
    rw [hn] at h
    have hz:(List.ofFn fun j=>UnaryTupleEmit.field (List.replicate (x j) false)).drop (i.val+1)=[]:=by
      apply List.drop_eq_nil_iff.mpr;simp;omega
    have htail:rest=tail:=by simp [rest,hz]
    rw [htail] at h
    have hres:r'=(fun j=>if i.val≤j.val then List.replicate (x j) false++r j else r j):=by
      funext j;by_cases hh:j=i
      · subst j;simp [r']
      · have hne:j.val≠i.val:=fun h=>hh (Fin.ext h)
        have hlt:¬i.val≤j.val:=by have:=j.isLt;omega
        simp [r',hh,hlt]
    have hhalt:TM2.step machine (cfg (some .done) (some true) r' tail)=some (cfg none none r' tail):=rfl
    refine ⟨x i+2+1,?_,?_⟩
    · rw [show K-i.val=1 by omega,Nat.one_mul];have hxi:=hU i;omega
    · rw [he,hz]
      simpa [hres] using ticks_join h (ticks_one hhalt)
termination_by K-i.val
decreasing_by omega
theorem encoded {K:ℕ} (hK:0<K) (x:Fin K→ℕ) (tail:List Bool) (U:ℕ) (hU:∀j,x j≤U):
    ∃ n≤K*(U+2)+1,Ticks (TM2.step machine) n
      (cfg (some (start K)) none (fun _=>[]) (wire x++tail))
      (cfg none none (fun j=>List.replicate (x j) false) tail) :=by
  simpa [start,hK,wire] using from_rank ⟨0,hK⟩ (fun _=>[]) x tail none U hU
end SharpSparseBases.Algorithm.Binary.UnaryTupleRead
