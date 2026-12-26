module
public import SharpSparseBases.AlgorithmMachineLocalRouteCopy
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridFanoutTail
open Turing ConditionalTM2 CountedStackCompiler StackLinker
abbrev Bank:=LocalRouteCopy.Bank
abbrev Alphabet {S D:ℕ} (_:Bank S D):=Bool
abbrev Reg:=Option Bool
inductive Phase (D:ℕ)| copy (p:LocalRouteCopy.Phase D) | trim (j:Fin D) | done
deriving DecidableEq,Fintype,Inhabited
abbrev Stmt S D:=TM2.Stmt (Alphabet (S:=S) (D:=D)) (Phase D) Reg
abbrev Cfg S D:=TM2.Cfg (Alphabet (S:=S) (D:=D)) (Phase D) Reg
def layout {S D:ℕ}:Layout (LocalRouteCopy.Alphabet (S:=S) (D:=D)) (Alphabet (S:=S) (D:=D)):=⟨Function.Embedding.refl _,fun _=>Equiv.refl Bool⟩
def firstTrim (D:ℕ):Phase D:=if h:0<D then .trim ⟨0,h⟩ else .done
def next {D:ℕ} (j:Fin D):Phase D:=if h:j.val+1<D then .trim ⟨j.val+1,h⟩ else .done
def machine {S D:ℕ} (route:Fin D→Fin S) (trim:Fin D→Bool):Phase D→Stmt S D
 | .copy p=>relocate layout Phase.copy (fun _=>firstTrim D) (LocalRouteCopy.machine route p)
 | .trim j=>if trim j then .pop (.dest j) (fun _ _=>none) (.goto fun _=>next j) else .goto fun _=>next j
 | .done=>.halt
def cfg {S D:ℕ} (p:Option (Phase D)) (v:Reg) (src:Fin S→List Bool) (dest:Fin D→List Bool):Cfg S D:=⟨p,v,LocalRouteCopy.owners src dest⟩
theorem stack_calls {S D:ℕ} (route:Fin D→Fin S) (trim:Fin D→Bool) (p:Phase D):stackCalls (machine route trim p)≤3:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact LocalRouteCopy.stack_calls route p
  | trim j=>cases h:trim j <;> simp [machine,h,stackCalls]
  | done=>simp [machine,stackCalls]
def trimmed (b:Bool) (xs:List Bool):List Bool:=if b then xs.tail else xs
set_option linter.unusedSimpArgs false in
theorem trim_step {S D:ℕ} (route:Fin D→Fin S) (trim:Fin D→Bool) (j:Fin D) (src:Fin S→List Bool) (dest:Fin D→List Bool):
    TM2.step (machine route trim) (cfg (some (.trim j)) none src dest)=some (cfg (some (next j)) none src (Function.update dest j (trimmed (trim j) (dest j)))):=by
  cases h:trim j with
  | false=>
    have he:Function.update dest j (trimmed false (dest j))=dest:=by
      funext i;by_cases hi:i=j <;> simp_all [Function.update,trimmed]
    simp [TM2.step,TM2.stepAux,machine,h,cfg,he]
  | true=>
    cases hs:dest j with
    | nil=>
      simp [TM2.step,TM2.stepAux,machine,h,cfg,LocalRouteCopy.owners,hs,Function.update,trimmed]
      funext k;cases k with
      | source i | work=>rfl
      | dest i=>by_cases hi:i=j <;> simp_all [LocalRouteCopy.owners,Function.update]
    | cons a xs=>
      simp [TM2.step,TM2.stepAux,machine,h,cfg,LocalRouteCopy.owners,hs,Function.update,trimmed]
      funext k;cases k with
      | source i | work=>rfl
      | dest i=>by_cases hi:i=j <;> simp_all [LocalRouteCopy.owners,Function.update]
set_option linter.unusedSimpArgs false in
theorem trim_run {S D:ℕ} (route:Fin D→Fin S) (trim:Fin D→Bool) (i:Fin D) (src:Fin S→List Bool) (dest:Fin D→List Bool):
    Ticks (TM2.step (machine route trim)) (D-i.val+1)
      (cfg (some (.trim i)) none src dest)
      (cfg none none src (fun j=>if i.val≤j.val then trimmed (trim j) (dest j) else dest j)):=by
  let d':=Function.update dest i (trimmed (trim i) (dest i))
  have h0:=ticks_one (trim_step route trim i src dest)
  by_cases hi:i.val+1<D
  · rw [next,dite_eq_left hi] at h0
    have h1:=trim_run route trim ⟨i.val+1,hi⟩ src d'
    have he:(fun (j:Fin D)=>if i.val+1≤j.val then trimmed (trim j) (d' j) else d' j)
      =(fun j=>if i.val≤j.val then trimmed (trim j) (dest j) else dest j):=by
      funext j
      by_cases hj:j=i
      · subst j;simp [d',Function.update]
      · have hiff:i.val+1≤j.val↔i.val≤j.val:=by
          have hne:j.val≠i.val:=fun h=>hj (Fin.ext h);omega
        simp [d',Function.update,hj,hiff]
    simp only [Fin.val_mk] at h1
    rw [he] at h1
    have ht:=ticks_join h0 h1
    convert ht using 1
    omega
  · rw [next,dite_eq_right hi] at h0
    have he:d'=(fun j=>if i.val≤j.val then trimmed (trim j) (dest j) else dest j):=by
      funext j
      by_cases hj:j=i
      · subst j;simp [d',Function.update]
      · have hn:¬i.val≤j.val:=by have hne:j.val≠i.val:=fun h=>hj (Fin.ext h);omega
        simp [d',Function.update,hj,hn]
    have h1:TM2.step (machine route trim) (cfg (some .done) none src d')=some (cfg none none src d'):=rfl
    have ht:=ticks_join h0 (ticks_one h1)
    rw [he] at ht
    convert ht using 1
    omega
termination_by D-i.val
decreasing_by omega
theorem encoded {S D:ℕ} (hD:0<D) (route:Fin D→Fin S) (trim:Fin D→Bool) (src:Fin S→List Bool) (v:Reg):
    Ticks (TM2.step (machine route trim)) (LocalRouteCopy.priceFrom route ⟨0,hD⟩ src+D+1)
      (cfg (some (.copy (.copy ⟨0,hD⟩ .take))) v src (fun _=>[]))
      (cfg none none src (fun j=>trimmed (trim j) (src (route j)))):=by
  have h:=LocalRouteCopy.encoded_from route ⟨0,hD⟩ src (fun _=>[]) v
  simp only [Nat.zero_le,ite_true,List.append_nil] at h
  have hr:Related layout Phase.copy (fun _=>firstTrim D) (LocalRouteCopy.cfg (some (.copy ⟨0,hD⟩ .take)) v src (fun _=>[]))
    (cfg (some (.copy (.copy ⟨0,hD⟩ .take))) v src (fun _=>[])):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (LocalRouteCopy.owners src (fun _=>[]) k).map id=_;rw [List.map_id];rfl
  obtain ⟨s0,h0,hp,hf⟩:=halt_to_next layout Phase.copy (fun _=>firstTrim D) (LocalRouteCopy.machine route) (machine route trim) (fun _=>rfl) h hr
  have he:s0=LocalRouteCopy.owners src (fun j=>src (route j)):=by
    funext k
    have hh:=congrFun hp k
    change (s0 k).map id=_ at hh
    rw [List.map_id] at hh
    exact hh
  subst s0
  have h1:=trim_run route trim ⟨0,hD⟩ src (fun j=>src (route j))
  simp only [Nat.zero_le,ite_true,Nat.sub_zero] at h1
  simp [firstTrim,hD] at h0
  have hh:=ticks_join h0 h1
  simpa [cfg,Nat.add_assoc] using hh
end SharpSparseBases.Algorithm.Binary.GridFanoutTail
