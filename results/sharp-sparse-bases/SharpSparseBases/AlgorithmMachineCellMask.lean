module
public import SharpSparseBases.AlgorithmMachineAxisOneHot
import Mathlib.Tactic
/-! Actual concatenated singleton cell mask from the unary
odometer coordinates. Index zero is the fastest (last alphabet)
coordinate; prepending blocks in ascending odometer index gives the
canonical row→middle→last contiguous mask. All rank/complement owners
are preserved and the box mask is physically emitted. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CellMask
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank (K:ℕ) | lo (i:Fin K) | hi (i:Fin K) | saved | out deriving DecidableEq, Repr, Fintype
inductive Phase (K:ℕ) | axis (i:Fin K) (p:AxisOneHot.Phase) | done deriving DecidableEq, Repr
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
abbrev Banks (K:ℕ):=Fin K→List Bool

def slot {K:ℕ} (i:Fin K):AxisOneHot.Bank→Bank K
  | .lo=>.lo i | .hi=>.hi i | .saved=>.saved | .out=>.out
def layout {K:ℕ} (i:Fin K):Layout AxisOneHot.Alphabet (@Alphabet K):=
  ⟨⟨slot i,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def nextPhase {K:ℕ} (i:Fin K) (_:Register):Phase K:=
  if h:i.val+1<K then .axis ⟨i.val+1,h⟩ (.read true) else .done
def firstPhase (K:ℕ):Phase K:=
  if h:0<K then .axis ⟨0,h⟩ (.read true) else .done
def machine {K:ℕ}:Phase K→Stmt K
  | .axis i p=>relocate (layout i) (Phase.axis i) (nextPhase i) (AxisOneHot.machine p)
  | .done=>.halt
def owners {K:ℕ} (L H:Banks K) (saved out:List Bool):Bank K→List Bool
  | .lo i=>L i | .hi i=>H i | .saved=>saved | .out=>out
def cfg {K:ℕ} (p:Option (Phase K)) (r:Register) (L H:Banks K) (saved out:List Bool):Cfg K:=
  ⟨p,r,owners L H saved out⟩

theorem stack_calls {K:ℕ} (p:Phase K):stackCalls (machine p)≤3:=by
  cases p with
  | axis i p=>rw [machine,relocate_calls];exact AxisOneHot.stack_calls p
  | done=>simp [machine,stackCalls]

theorem axisRun {K:ℕ} (i:Fin K) (L H:Banks K) (tail:List Bool) (r:Register):
    Ticks (TM2.step machine) (2*((L i).length+(H i).length)+6)
      (cfg (some (.axis i (.read true))) r L H [] tail)
      (cfg (some (nextPhase i none)) none L H [] (AxisOneHot.oneHot (L i).length (H i).length++tail)) := by
  have h:=AxisOneHot.encoded_onehot (L i) (H i) tail r
  have hrel:Related (layout i) (Phase.axis i) (nextPhase i)
      (AxisOneHot.cfg (some (.read true)) r (L i) (H i) [] tail)
      (cfg (some (.axis i (.read true))) r L H [] tail):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  obtain ⟨t,ht,he,hf⟩:=halt_to_next (layout i) (Phase.axis i) (nextPhase i) AxisOneHot.machine machine (fun _=>rfl) h hrel
  have Ht:t=owners L H [] (AxisOneHot.oneHot (L i).length (H i).length++tail):=by
    funext k
    cases k with
    | lo j=>
      by_cases hj:j=i
      · subst j;have e:=congrFun he AxisOneHot.Bank.lo;change List.map id _ = _ at e;rw [List.map_id] at e;exact e
      · exact hf _ (by intro k;cases k <;> simp [layout,slot,hj])
    | hi j=>
      by_cases hj:j=i
      · subst j;have e:=congrFun he AxisOneHot.Bank.hi;change List.map id _ = _ at e;rw [List.map_id] at e;exact e
      · exact hf _ (by intro k;cases k <;> simp [layout,slot,hj])
    | saved=>have e:=congrFun he AxisOneHot.Bank.saved;change List.map id _ = _ at e;rw [List.map_id] at e;exact e
    | out=>have e:=congrFun he AxisOneHot.Bank.out;change List.map id _ = _ at e;rw [List.map_id] at e;exact e
  rw [Ht] at ht
  exact ht

def emitFrom {K:ℕ} (i:Fin K) (L H:Banks K) (tail:List Bool):List Bool:=
  let block:=AxisOneHot.oneHot (L i).length (H i).length++tail
  if h:i.val+1<K then emitFrom ⟨i.val+1,h⟩ L H block else block
termination_by K-i.val
decreasing_by omega

def emit {K:ℕ} (L H:Banks K) (tail:List Bool):List Bool:=
  if h:0<K then emitFrom ⟨0,h⟩ L H tail else tail

theorem emitFrom_encoded {K:ℕ} (i:Fin K) (L H:Banks K) (tail:List Bool) (r:Register) (U:ℕ)
    (hU:∀j,(L j).length+(H j).length≤U) :
    ∃n≤(K-i.val)*(2*U+6)+1,Ticks (TM2.step machine) n
      (cfg (some (.axis i (.read true))) r L H [] tail)
      (cfg none none L H [] (emitFrom i L H tail)) := by
  unfold emitFrom
  have h1:=axisRun i L H tail r
  have hb:=hU i
  by_cases hi:i.val+1<K
  · rw [dite_eq_left hi]
    have hnext:nextPhase i none=.axis ⟨i.val+1,hi⟩ (.read true):=by simp [nextPhase,hi]
    rw [hnext] at h1
    obtain ⟨n,hn,h2⟩:=emitFrom_encoded ⟨i.val+1,hi⟩ L H (AxisOneHot.oneHot (L i).length (H i).length++tail) none U hU
    refine ⟨_,?_,ticks_join h1 h2⟩
    change n≤(K-(i.val+1))*(2*U+6)+1 at hn
    rw [show K-i.val=K-(i.val+1)+1 by omega,Nat.add_mul,one_mul]
    omega
  · rw [dite_eq_right hi]
    have hnext:nextPhase i none=.done:=by simp [nextPhase,hi]
    rw [hnext] at h1
    have hh:TM2.step machine (cfg (some .done) none L H [] (AxisOneHot.oneHot (L i).length (H i).length++tail))=
      some (cfg none none L H [] (AxisOneHot.oneHot (L i).length (H i).length++tail)):=rfl
    refine ⟨_,?_,ticks_join h1 (ticks_one hh)⟩
    rw [show K-i.val=1 by omega,one_mul]
    omega
termination_by K-i.val
decreasing_by omega

theorem encoded_emit {K:ℕ} (L H:Banks K) (tail:List Bool) (r:Register) (U:ℕ)
    (hU:∀j,(L j).length+(H j).length≤U) (h:0<K) :
    ∃n≤K*(2*U+6)+1,Ticks (TM2.step machine) n
      (cfg (some (firstPhase K)) r L H [] tail)
      (cfg none none L H [] (emit L H tail)) := by
  simpa [firstPhase,emit,h] using emitFrom_encoded ⟨0,h⟩ L H tail r U hU


theorem emitFrom_length {K:ℕ} (i:Fin K) (L H:Banks K) (tail:List Bool) (U:ℕ)
    (hU:∀j,(L j).length+(H j).length+1≤U) :
    (emitFrom i L H tail).length≤(K-i.val)*U+tail.length := by
  unfold emitFrom
  have hb:=hU i
  have hl:(AxisOneHot.oneHot (L i).length (H i).length++tail).length=(L i).length+(H i).length+1+tail.length:=by
    simp [AxisOneHot.oneHot_length]
  by_cases hi:i.val+1<K
  · rw [dite_eq_left hi]
    have h:=emitFrom_length ⟨i.val+1,hi⟩ L H (AxisOneHot.oneHot (L i).length (H i).length++tail) U hU
    rw [hl] at h
    change _≤(K-(i.val+1))*U+((L i).length+(H i).length+1+tail.length) at h
    rw [show K-i.val=K-(i.val+1)+1 by omega,Nat.add_mul,one_mul]
    omega
  · rw [dite_eq_right hi,hl,show K-i.val=1 by omega,one_mul]
    omega
termination_by K-i.val
decreasing_by omega

theorem emit_length {K:ℕ} (L H:Banks K) (tail:List Bool) (U:ℕ)
    (hU:∀j,(L j).length+(H j).length+1≤U) :
    (emit L H tail).length≤K*U+tail.length := by
  by_cases h:0<K
  · simpa [emit,h] using emitFrom_length ⟨0,h⟩ L H tail U hU
  · simp [emit,h]

end SharpSparseBases.Algorithm.Binary.CellMask
