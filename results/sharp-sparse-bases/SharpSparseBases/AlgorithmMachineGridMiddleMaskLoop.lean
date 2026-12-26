module
public import SharpSparseBases.AlgorithmMachineGridMiddleMaskAxis
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridMiddleMaskLoop
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank (d:ℕ) | rank (i:Fin d) | size (i:Fin d) | child (b:PrefixMask.Bank) | work | temp | out
 deriving DecidableEq,Repr,Fintype
abbrev Alphabet {d:ℕ} (_:Bank d):=Bool
abbrev Register:=Option Bool
inductive Phase (d:ℕ) | axis (i:Fin d) (p:GridMiddleMaskAxis.Phase) | done deriving DecidableEq
abbrev Cfg (d:ℕ):=TM2.Cfg (@Alphabet d) (Phase d) Register
abbrev Stmt (d:ℕ):=TM2.Stmt (@Alphabet d) (Phase d) Register
def slot {d:ℕ} (i:Fin d):GridMiddleMaskAxis.Bank→Bank d
 | .inl (.source j)=>if j=0 then .rank i else .size i
 | .inl (.child b)=>.child b
 | .inl .work=>.work
 | .inr false=>.temp | .inr true=>.out
def slotBack {d:ℕ}:Bank d→GridMiddleMaskAxis.Bank
 | .rank _=>.inl (.source 0)
 | .size _=>.inl (.source 1)
 | .child b=>.inl (.child b)
 | .work=>.inl .work
 | .temp=>.inr false
 | .out=>.inr true
theorem slot_inj {d:ℕ} (i:Fin d):Function.Injective (slot i):=by
  apply Function.LeftInverse.injective (g:=slotBack)
  intro a
  cases a with
  | inl a=>cases a with
    | source j=>fin_cases j <;> rfl
    | _=>rfl
  | inr a=>cases a <;> rfl
def layout {d:ℕ} (i:Fin d):Layout GridMiddleMaskAxis.Alphabet (@Alphabet d):=
  ⟨⟨slot i,slot_inj i⟩,fun _=>Equiv.refl Bool⟩
def phaseAt (d n:ℕ):Phase d:=if h:0<n∧n≤d then .axis ⟨n-1,by omega⟩ GridMiddleMaskAxis.start else .done
def machine {d:ℕ}:Phase d→Stmt d
 | .axis i p=>relocate (layout i) (Phase.axis i) (fun _=>phaseAt d i.val) (GridMiddleMaskAxis.machine p)
 | .done=>.halt
def owners {d:ℕ} (ranks sizes:Fin d→List Bool) (out:List Bool):Bank d→List Bool
 | .rank i=>ranks i | .size i=>sizes i | .out=>out | _=>[]
def cfg {d:ℕ} (p:Option (Phase d)) (r:Register) (ranks sizes:Fin d→List Bool) (out:List Bool):Cfg d:=
  ⟨p,r,owners ranks sizes out⟩
def ranks {d:ℕ} (N:Fin d→ℕ) (xs:∀i,List (Fin (N i))):Fin d→List Bool:=fun i=>UnaryRecordLookup.wire ((xs i).map Fin.val)
def sizes {d:ℕ} (N:Fin d→ℕ):Fin d→List Bool:=fun i=>List.replicate (N i) false
def masks {d:ℕ} (N:Fin d→ℕ) (xs:∀i,List (Fin (N i))):Fin d→List Bool:=fun i=>Bitmap.mask (xs i).toFinset
def axisPrice {d:ℕ} (N:Fin d→ℕ) (xs:∀i,List (Fin (N i))) (i:Fin d):ℕ:=
  let pre:=(xs i).map Fin.val
  LocalRouteCopy.priceFrom id 0 (GridMiddleMaskAxis.source (N i) pre)+1+
    ((pre.map (fun j=>4*j+6)).sum+2)+2*((masks N xs i).length+2)+1
theorem axis_run {d:ℕ} (N:Fin d→ℕ) (xs:∀i,List (Fin (N i))) (i:Fin d) (out:List Bool):
    Ticks (TM2.step machine) (axisPrice N xs i)
      (cfg (some (.axis i GridMiddleMaskAxis.start)) none (ranks N xs) (sizes N) out)
      (cfg (some (phaseAt d i.val)) none (ranks N xs) (sizes N) (masks N xs i++out)):=by
  apply exact_handoff (layout i) (Phase.axis i) (fun _=>phaseAt d i.val) GridMiddleMaskAxis.machine machine (fun _=>rfl)
    (GridMiddleMaskAxis.encoded (xs i) out)
  · refine ⟨rfl,rfl,?_⟩
    funext b
    cases b with
    | inl b=>cases b with
      | source j=>fin_cases j <;> change (_:List Bool).map id=_ <;> exact List.map_id _
      | child b=>rfl
      | work=>rfl
    | inr b=>cases b <;> change (_:List Bool).map id=_ <;> exact List.map_id _
  · funext b
    cases b with
    | inl b=>cases b with
      | source j=>fin_cases j <;> change (_:List Bool).map id=_ <;> exact List.map_id _
      | child b=>rfl
      | work=>rfl
    | inr b=>cases b <;> change (_:List Bool).map id=_ <;> exact List.map_id _
  · intro b hb
    cases b with
    | out=>exact False.elim (hb (.inr true) rfl)
    | _=>rfl
def segments {d:ℕ} (N:Fin d→ℕ) (xs:∀i,List (Fin (N i))) (n:ℕ):List Bool:=
  ((List.ofFn (masks N xs)).drop n).flatten
def cost {d:ℕ} (N:Fin d→ℕ) (xs:∀i,List (Fin (N i))) (n:ℕ):ℕ:=
  ((List.ofFn (axisPrice N xs)).take n).sum
theorem segment_step {d:ℕ} (N:Fin d→ℕ) (xs:∀i,List (Fin (N i))) (n:ℕ) (hn:n<d):
    segments N xs n=masks N xs ⟨n,hn⟩++segments N xs (n+1):=by
  unfold segments
  rw [List.drop_eq_getElem_cons (by simpa using hn),List.getElem_ofFn]
  rfl
theorem cost_step {d:ℕ} (N:Fin d→ℕ) (xs:∀i,List (Fin (N i))) (n:ℕ) (hn:n<d):
    cost N xs (n+1)=axisPrice N xs ⟨n,hn⟩+cost N xs n:=by
  unfold cost
  rw [List.take_succ_eq_append_getElem (by simpa using hn),List.getElem_ofFn,List.sum_append]
  simp;omega
theorem run {d:ℕ} (N:Fin d→ℕ) (xs:∀i,List (Fin (N i))) (n:ℕ) (hn:n≤d) (tail:List Bool):
    Ticks (TM2.step machine) (cost N xs n)
      (cfg (some (phaseAt d n)) none (ranks N xs) (sizes N) (segments N xs n++tail))
      (cfg (some .done) none (ranks N xs) (sizes N) (segments N xs 0++tail)):=by
  induction n with
  | zero=>exact .nil _
  | succ n ih=>
    have hn':n<d:=by omega
    have h:=axis_run N xs ⟨n,hn'⟩ (segments N xs (n+1)++tail)
    have hphase:phaseAt d (n+1)=.axis ⟨n,hn'⟩ GridMiddleMaskAxis.start:=by simp [phaseAt,hn]
    rw [hphase,cost_step N xs n hn']
    rw [←List.append_assoc,←segment_step N xs n hn'] at h
    exact ticks_join h (ih (by omega))
theorem encoded {d:ℕ} (N:Fin d→ℕ) (xs:∀i,List (Fin (N i))) (tail:List Bool):
    Ticks (TM2.step machine) (cost N xs d+1)
      (cfg (some (phaseAt d d)) none (ranks N xs) (sizes N) tail)
      (cfg none none (ranks N xs) (sizes N) ((List.ofFn (masks N xs)).flatten++tail)):=by
  have h:=run N xs d le_rfl tail
  have he:segments N xs d=[]:=by unfold segments;rw [List.drop_eq_nil_of_le (by simp)];rfl
  rw [he,List.nil_append] at h
  exact ticks_join h (ticks_one (by rfl))
end SharpSparseBases.Algorithm.Binary.GridMiddleMaskLoop
