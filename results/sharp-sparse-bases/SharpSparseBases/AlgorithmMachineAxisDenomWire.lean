module
public import SharpSparseBases.AlgorithmMachineMultiplierWordEmit
public import SharpSparseBases.AlgorithmMachineStackLinker
import Mathlib.Tactic
/-! Actual ordered denominator stream from raw padded axis denominator
words. Retains every input word; each record emitted physically, then
the complete reverse aggregate is physically moved back to source
sequence order. No precomputed denominator list or product word. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AxisDenomWire
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank (K:ℕ) | word (i:Fin K) | work | rev | out deriving DecidableEq, Repr, Fintype
inductive Phase (K:ℕ) | emit (i:Fin K) (p:MultiplierWordEmit.Phase) | after (i:Fin K) | seed | reverse | done
deriving DecidableEq, Repr
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
def slot {K:ℕ} (i:Fin K):MultiplierWordEmit.Bank→Bank K | .word=>.word i | .work=>.work | .rev=>.rev
def layout {K:ℕ} (i:Fin K):Layout MultiplierWordEmit.Alphabet (@Alphabet K):=
  ⟨⟨slot i,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def go {K:ℕ} (p:Phase K):Stmt K:=.goto fun _=>p
def machine {K:ℕ}:Phase K→Stmt K
  | .emit i p=>relocate (layout i) (Phase.emit i) (fun _=>.after i) (MultiplierWordEmit.machine p)
  | .after i=>.goto fun _=>if h:i.val+1<K then .emit ⟨i.val+1,h⟩ .reverse else .seed
  | .seed=>.push .rev (fun _=>false) (go .reverse)
  | .reverse=>.pop .rev (fun _ b=>b) (.branch Option.isSome (.push .out (fun b=>b.getD false) (go .reverse)) (go .done))
  | .done=>.halt
def start (K:ℕ):Phase K:=if h:0<K then .emit ⟨0,h⟩ .reverse else .seed
def owners {K:ℕ} (words:Fin K→List Bool) (rev out:List Bool):Bank K→List Bool
  | .word i=>words i | .rev=>rev | .out=>out | .work=>[]
def cfg {K:ℕ} (p:Option (Phase K)) (v:Register) (words:Fin K→List Bool) (rev out:List Bool):Cfg K:=
  ⟨p,v,owners words rev out⟩
theorem stack_calls {K:ℕ} (p:Phase K):stackCalls (machine p)≤4:=by
  cases p with
  | emit i p=>rw [machine,relocate_calls];exact MultiplierWordEmit.stack_calls p
  | _=>simp [machine,go,stackCalls]
theorem liftExact {J P:Type} [DecidableEq J]
    {h:ℕ}
    (e:Layout (fun _:J=>Bool) (@Alphabet h)) (tag:P→Phase h) (finish:Register→Phase h)
    (child:P→TM2.Stmt (fun _:J=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:J=>Bool) P Register} {v:Register} {s:J→List Bool}
    (ht:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank h→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step (@machine h)) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child machine code ht ha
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

theorem emitRun {K:ℕ} (i:Fin K) (words:Fin K→List Bool) (rev:List Bool) (v:Register):
    Ticks (TM2.step machine) (2*(words i).length+3)
      (cfg (some (.emit i .reverse)) v words rev [])
      (cfg (some (.after i)) none words ((MultiplierWordEmit.record (words i)).reverse++rev) []):=by
  have h:=MultiplierWordEmit.encoded_word (words i) rev v
  apply liftExact (layout i) (Phase.emit i) (fun _=>.after i) MultiplierWordEmit.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j with
    | rev=>exact (hj .rev rfl).elim
    | _=>rfl
theorem afterStep {K:ℕ} (i:Fin K) (words:Fin K→List Bool) (rev:List Bool):
    TM2.step machine (cfg (some (.after i)) none words rev [])=
      some (cfg (some (if h:i.val+1<K then .emit ⟨i.val+1,h⟩ .reverse else .seed)) none words rev []):=rfl

def records {K:ℕ} (words:Fin K→List Bool):List Bool:=(List.ofFn fun i=>MultiplierWordEmit.record (words i)).flatten

theorem collectRun {K:ℕ} (i:Fin K) (words:Fin K→List Bool) (rev:List Bool) (U:ℕ) (hU:∀j,(words j).length≤U) (v:Register):
    ∃n≤(K-i.val)*(2*U+4),Ticks (TM2.step machine) n
      (cfg (some (.emit i .reverse)) v words rev [])
      (cfg (some .seed) none words
        (((List.ofFn fun j=>MultiplierWordEmit.record (words j)).drop i.val).flatten.reverse++rev) []):=by
  have h1:=emitRun i words rev v
  have h2:=ticks_one (afterStep i words ((MultiplierWordEmit.record (words i)).reverse++rev))
  have hi:i.val<(List.ofFn fun j=>MultiplierWordEmit.record (words j)).length:=by simp
  rw [List.drop_eq_getElem_cons hi,List.getElem_ofFn,List.flatten_cons,List.reverse_append,List.append_assoc]
  by_cases h:i.val+1<K
  · rw [dite_eq_left h] at h2
    obtain ⟨n,hn,h3⟩:=collectRun ⟨i.val+1,h⟩ words ((MultiplierWordEmit.record (words i)).reverse++rev) U hU none
    refine ⟨2*(words i).length+3+1+n,?_,?_⟩
    · have he:K-i.val=K-(i.val+1)+1:=by omega
      rw [he,Nat.add_mul,one_mul]
      have H:=hU i
      change n≤(K-(i.val+1))*(2*U+4) at hn
      omega
    · exact ticks_join (ticks_join h1 h2) h3
  · rw [dite_eq_right h] at h2
    have he:(List.ofFn fun j=>MultiplierWordEmit.record (words j)).drop (i.val+1)=[]:=by
      apply List.drop_eq_nil_iff.mpr;simp;omega
    rw [he]
    refine ⟨2*(words i).length+3+1,?_,?_⟩
    · have H:=hU i
      have he:K-i.val=1:=by omega
      rw [he,one_mul]
      omega
    · simpa using ticks_join h1 h2
termination_by K-i.val
decreasing_by omega

set_option linter.unusedSimpArgs false in
theorem seedStep {K:ℕ} (words:Fin K→List Bool) (rev:List Bool) (v:Register):
    TM2.step machine (cfg (some .seed) v words rev [])=
      some (cfg (some .reverse) v words (false::rev) []):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem reverseStep {K:ℕ} (words:Fin K→List Bool) (x:Bool) (rev out:List Bool) (v:Register):
    TM2.step machine (cfg (some .reverse) v words (x::rev) out)=
      some (cfg (some .reverse) (some x) words rev (x::out)):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem reverseEnd {K:ℕ} (words:Fin K→List Bool) (out:List Bool) (v:Register):
    TM2.step machine (cfg (some .reverse) v words [] out)=
      some (cfg (some .done) none words [] out):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update]
theorem reverseRun {K:ℕ} (words:Fin K→List Bool) (rev out:List Bool) (v:Register):
    Ticks (TM2.step machine) (rev.length+1)
      (cfg (some .reverse) v words rev out)
      (cfg (some .done) none words [] (rev.reverse++out)):=by
  induction rev generalizing out v with
  | nil=>exact ticks_one (reverseEnd words out v)
  | cons x xs ih=>simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (reverseStep words x xs out v)) (ih (x::out) (some x)))

theorem encoded_wire {K:ℕ} (words:Fin K→List Bool) (U:ℕ) (hU:∀j,(words j).length≤U):
    ∃n≤K*(2*U+4)+(records words).length+4,Ticks (TM2.step machine) n
      (cfg (some (start K)) none words [] [])
      (cfg none none words [] (records words++[false])):=by
  have hprefix:∃n≤K*(2*U+4),Ticks (TM2.step machine) n
    (cfg (some (start K)) none words [] []) (cfg (some .seed) none words (records words).reverse []):=by
    by_cases h:0<K
    · obtain ⟨n,hn,h1⟩:=collectRun ⟨0,h⟩ words [] U hU none
      exact ⟨n,by simpa using hn,by simpa [start,h,records] using h1⟩
    · have he:K=0:=by omega
      subst K
      exact ⟨0,by simp,by simpa [start,records] using Ticks.nil (cfg (some (.seed:Phase 0)) none words [] [])⟩
  obtain ⟨n,hn,h1⟩:=hprefix
  have h2:=ticks_one (seedStep words (records words).reverse none)
  have h3:=reverseRun words (false::(records words).reverse) [] none
  simp only [List.length_cons,List.length_reverse,List.reverse_cons,List.reverse_reverse,List.append_nil] at h3
  have h4:TM2.step machine (cfg (some .done) none words [] (records words++[false]))=
    some (cfg none none words [] (records words++[false])):=rfl
  refine ⟨n+1+((records words).length+1+1)+1,?_,ticks_join (ticks_join (ticks_join h1 h2) h3) (ticks_one h4)⟩
  omega

theorem records_source {K:ℕ} (w:ℕ) (ds:Fin K→ℕ):
    records (fun i=>bits w (ds i))++[false]=MultiplierProduct.wire w (List.ofFn ds):=by
  unfold records MultiplierProduct.wire
  rw [List.flatMap_def,List.map_ofFn] -- checked exact literal list framing
  rfl

end SharpSparseBases.Algorithm.Binary.AxisDenomWire
