module
public import SharpSparseBases.AlgorithmMachineLocalUnaryInvariant
public import SharpSparseBases.AlgorithmMachineCompactCopy
import Mathlib.Tactic

/-! Physical serialization of one fixed-arity unary counter tuple.
Each coordinate is emitted from its actual rank bank with a paid
copy; the counter owner is preserved, the output stream is reverse
ordered for subsequent paid reversal. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UnaryTupleEmit
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank (K:ℕ) | rank (i:Fin K) | work | out deriving DecidableEq,Repr,Fintype
inductive Phase (K:ℕ) | openRank (i:Fin K) | copy (i:Fin K) (p:CompactCopy.Phase) | closeRank (i:Fin K) | done
deriving DecidableEq,Repr,Fintype
abbrev Alphabet {K:ℕ} (_:Bank K):=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
def start (K:ℕ):Phase K:=if h:0<K then .openRank ⟨0,h⟩ else .done
def next {K:ℕ} (i:Fin K):Phase K:=if h:i.val+1<K then .openRank ⟨i.val+1,h⟩ else .done
def copySlot {K:ℕ} (i:Fin K):CompactCopy.Bank→Bank K
  | .source=>.rank i | .work=>.work | .out=>.out
def copyLayout {K:ℕ} (i:Fin K):Layout CompactCopy.Alphabet (@Alphabet K):=
  ⟨⟨copySlot i,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine {K:ℕ}:Phase K→Stmt K
  | .openRank i=>.push .out (fun _=>true) (.goto fun _=>.copy i .take)
  | .copy i p=>relocate (copyLayout i) (.copy i) (fun _=>.closeRank i) (CompactCopy.machine p)
  | .closeRank i=>.push .out (fun _=>true) (.goto fun _=>next i)
  | .done=>.halt
def owners {K:ℕ} (L:Fin K→List Bool) (out:List Bool):Bank K→List Bool
  | .rank i=>L i | .work=>[] | .out=>out
def cfg {K:ℕ} (p:Option (Phase K)) (r:Register) (L:Fin K→List Bool) (out:List Bool):Cfg K:=
  ⟨p,r,owners L out⟩
def field (word:List Bool):List Bool:=true::word++[true]
def payload {K:ℕ} (L:Fin K→List Bool):List Bool:=(List.ofFn fun i=>field (L i)).reverse.flatten
theorem stack_calls {K:ℕ} (p:Phase K):stackCalls (machine p)≤3:=by
  cases p with
  | copy i p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | _=>simp [machine,stackCalls]
theorem one_field {K:ℕ} (i:Fin K) (L:Fin K→List Bool) (out:List Bool) (r:Register):
    Ticks (TM2.step machine) (2*(L i).length+5)
      (cfg (some (.openRank i)) r L out)
      (cfg (some (next i)) none L (field (L i)++out)) :=by
  have h₁:TM2.step machine (cfg (some (.openRank i)) r L out)=
      some (cfg (some (.copy i .take)) r L (true::out)):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners]
    funext k;cases k <;> rfl
  have hr:Related (copyLayout i) (.copy i) (fun _=>.closeRank i)
      (CompactCopy.cfg .take r (L i) [] (true::out))
      (cfg (some (.copy i .take)) r L (true::out)):=by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,copyLayout,copySlot,CompactCopy.cfg,CompactCopy.owners,cfg,owners]
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (copyLayout i) (.copy i) (fun _=>.closeRank i)
    CompactCopy.machine machine (fun _=>rfl) (CompactCopy.encoded_copy (L i) (true::out) r) hr
  have he:u=owners L (L i++true::out):=by
    funext k
    cases k with
    | out=>have h:=congrFun hp CompactCopy.Bank.out;change (u .out).map id=_ at h;simpa [owners,CompactCopy.owners] using h
    | work=>have h:=congrFun hp CompactCopy.Bank.work;change (u .work).map id=_ at h;simpa [owners,CompactCopy.owners] using h
    | rank j=>
      by_cases hj:j=i
      · subst j;have h:=congrFun hp CompactCopy.Bank.source;change (u (.rank i)).map id=_ at h;simpa [owners,CompactCopy.owners] using h
      · exact hf _ (by intro z;cases z <;> simp [copyLayout,copySlot,hj])
  rw [he] at hu
  have h₂:TM2.step machine (cfg (some (.closeRank i)) none L (L i++true::out))=
      some (cfg (some (next i)) none L (field (L i)++out)):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,field]
    funext k;cases k <;> rfl
  have h:=ticks_join (ticks_join (ticks_one h₁) hu) (ticks_one h₂)
  convert h using 1;omega

theorem from_rank {K:ℕ} (i:Fin K) (L:Fin K→List Bool) (out:List Bool) (r:Register)
    (U:ℕ) (hU:∀ j,(L j).length≤U):
    ∃ n≤(K-i.val)*(2*U+5)+1,
      Ticks (TM2.step machine) n (cfg (some (.openRank i)) r L out)
        (cfg none none L (((List.ofFn fun j=>field (L j)).drop i.val).reverse.flatten++out)) :=by
  have hi:i.val<(List.ofFn fun j=>field (L j)).length:=by simp
  have he:=List.drop_eq_getElem_cons hi
  rw [List.getElem_ofFn] at he
  have h:=one_field i L out r
  by_cases hj:i.val+1<K
  · have hn:next i=.openRank ⟨i.val+1,hj⟩:=by simp [next,hj]
    rw [hn] at h
    obtain ⟨n,hn',hr⟩:=from_rank ⟨i.val+1,hj⟩ L (field (L i)++out) none U hU
    refine ⟨2*(L i).length+5+n,?_,?_⟩
    · have hh:=hU i
      change n≤(K-(i.val+1))*(2*U+5)+1 at hn'
      rw [show K-i.val=K-(i.val+1)+1 by omega,Nat.add_mul,one_mul]
      omega
    · rw [he,List.reverse_cons,List.flatten_append,List.flatten_singleton,List.append_assoc]
      exact ticks_join h hr
  · have hn:next i=.done:=by simp [next,hj]
    rw [hn] at h
    have hz:(List.ofFn fun j=>field (L j)).drop (i.val+1)=[]:=by
      apply List.drop_eq_nil_iff.mpr; simp;omega
    have halt:TM2.step machine (cfg (some .done) none L (field (L i)++out))=
      some (cfg none none L (field (L i)++out)):=rfl
    refine ⟨2*(L i).length+5+1,?_,?_⟩
    · rw [show K-i.val=1 by omega,Nat.one_mul];have hh:=hU i;omega
    · rw [he,hz];simpa using ticks_join h (ticks_one halt)
termination_by K-i.val
decreasing_by omega
theorem encoded {K:ℕ} (L:Fin K→List Bool) (out:List Bool) (U:ℕ) (hK:0<K) (hU:∀ j,(L j).length≤U):
    ∃ n≤K*(2*U+5)+1,Ticks (TM2.step machine) n (cfg (some (start K)) none L out)
      (cfg none none L (payload L++out)) :=by
  simpa [start,hK,payload] using from_rank ⟨0,hK⟩ L out none U hU
end SharpSparseBases.Algorithm.Binary.UnaryTupleEmit
