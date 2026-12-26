module
public import SharpSparseBases.AlgorithmMachinePivotTokenField
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotTokenFields
open Turing CountedStackCompiler StackLinker ConditionalTM2
inductive Bank (K:ℕ) | field (i:Fin K) (b:InitialMaskField.Bank)
deriving DecidableEq,Repr,Fintype
inductive Phase (K:ℕ) | run (i:Fin K) (p:InitialMaskField.Phase) | done
deriving DecidableEq,Repr,Fintype
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
def layout {K:ℕ} (i:Fin K):Layout InitialMaskField.Alphabet (@Alphabet K):=
 ⟨⟨Bank.field i,fun _ _ h=>(Bank.field.inj h).2⟩,fun _=>Equiv.refl Bool⟩
def phaseAt (K n:ℕ):Phase K:=if hn:n<K then .run ⟨n,hn⟩ (.read true) else .done
def machine {K:ℕ} (b:Fin K→Bool):Phase K→Stmt K
 | .run i p=>relocate (layout i) (Phase.run i) (fun _=>phaseAt K (i.val+1)) (InitialMaskField.machine (b i) p)
 | .done=>.halt
def owners {K:ℕ} (b:Fin K→Bool) (src:Fin K→List Bool) (n:ℕ):Bank K→List Bool
 | .field i j=>InitialMaskField.owners (src i) [] (if i.val<n then List.replicate (src i).length (b i) else []) (if i.val<n then List.replicate ((src i).length-1) false else []) j
def cfg {K:ℕ} (q:Option (Phase K)) (b:Fin K→Bool) (src:Fin K→List Bool) (n:ℕ):Cfg K:=⟨q,none,owners b src n⟩
theorem stack_calls {K:ℕ} (b:Fin K→Bool) (p:Phase K):stackCalls (machine b p)≤4:=by
 cases p with
 | run i p=>rw [machine,relocate_calls];exact InitialMaskField.stack_calls (b i) p
 | done=>simp [machine,stackCalls]
def cost {K:ℕ} (src:Fin K→List Bool) (n:ℕ):ℕ:=
 ((List.ofFn fun i=>2*(src i).length+3).drop n).sum
theorem cost_step {K:ℕ} (src:Fin K→List Bool) (n:ℕ) (hn:n<K):
 cost src n=2*(src ⟨n,hn⟩).length+3+cost src (n+1):=by
 unfold cost;rw [List.drop_eq_getElem_cons (by simpa using hn),List.getElem_ofFn];rfl
theorem run {K:ℕ} (b:Fin K→Bool) (src:Fin K→List Bool) (n:ℕ) (hn:n≤K):
 Ticks (TM2.step (machine b)) (cost src n) (cfg (some (phaseAt K n)) b src n)
 (cfg (some .done) b src K):=by
 by_cases h:n<K
 · let i:Fin K:=⟨n,h⟩
   have hp:phaseAt K n=.run i (.read true):=by simp [phaseAt,h,i]
   have hChild:=PivotTokenField.encoded (b i) (src i) []
   have hrel:Related (layout i) (Phase.run i) (fun _=>phaseAt K (i.val+1))
    (InitialMaskField.cfg (some (.read true)) none (src i) [] [] []) (cfg (some (.run i (.read true))) b src n):=by
     refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id]
     change owners b src n (.field i j)=InitialMaskField.owners (src i) [] [] [] j
     cases j <;> simp [owners,InitialMaskField.owners,i]
   obtain ⟨s,hs,hproj,hframe⟩:=halt_to_next (layout i) (Phase.run i) (fun _=>phaseAt K (i.val+1))
     (InitialMaskField.machine (b i)) (machine b) (fun _=>rfl) hChild hrel
   have he:s=owners b src (n+1):=by
     funext j;rcases j with ⟨j,k⟩
     by_cases hj:j=i
     · subst j;have H:=congrFun hproj k
       change (s (.field i k)).map id=InitialMaskField.owners (src i) [] (List.replicate (src i).length (b i)++[]) (List.replicate ((src i).length-1) false) k at H
       cases k <;> simpa [owners,InitialMaskField.owners,i] using H
     · have H:=hframe (.field j k) (by intro l e;exact hj (Bank.field.inj e).1)
       have hv:j.val≠n:=fun e=>hj (Fin.ext e)
       have hi:j.val<n+1↔j.val<n:=by omega
       simpa [cfg,owners,hi] using H
   rw [he] at hs
   rw [hp,cost_step src n h]
   exact ticks_join hs (run b src (n+1) (by omega))
 · have he:n=K:=by omega
   subst n
   have hz:cost src K=0:=by unfold cost;rw [List.drop_eq_nil_iff.mpr (by simp)];rfl
   rw [hz];simp only [phaseAt,lt_self_iff_false,dite_false];exact .nil _
termination_by K-n
decreasing_by omega
theorem encoded {K:ℕ} (b:Fin K→Bool) (src:Fin K→List Bool):
 Ticks (TM2.step (machine b)) (cost src 0+1)
 (cfg (some (phaseAt K 0)) b src 0) (cfg none b src K):=by
 exact ticks_join (run b src 0 (Nat.zero_le _)) (ticks_one rfl)
theorem output_mask {K:ℕ} (b:Fin K→Bool) (src:Fin K→List Bool) (i:Fin K):
 (cfg none b src K).stk (.field i .mask)=List.replicate (src i).length (b i):=by simp [cfg,owners,InitialMaskField.owners,i.isLt]
theorem output_tail {K:ℕ} (b:Fin K→Bool) (src:Fin K→List Bool) (i:Fin K):
 (cfg none b src K).stk (.field i .radix)=List.replicate ((src i).length-1) false:=by simp [cfg,owners,InitialMaskField.owners,i.isLt]
end SharpSparseBases.Algorithm.Binary.PivotTokenFields
