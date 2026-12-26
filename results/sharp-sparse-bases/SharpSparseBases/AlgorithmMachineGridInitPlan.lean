module
public import SharpSparseBases.AlgorithmMachineGridInitCommand
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridInitPlan
open Turing ConditionalTM2 StackLinker GridInitCommand GridSharedScore
inductive Phase (n:ℕ) | run (i:Fin n) (q:GridInitCommand.Phase) | done
def after {n:ℕ} {H:Type} (cs:Fin n→Command H) (i:Fin n):Phase n:=
  if h:i.val+1<n then .run ⟨i.val+1,h⟩ (start (cs ⟨i.val+1,h⟩).kind) else .done
def atIndex {n:ℕ} {H:Type} (cs:Fin n→Command H) (i:ℕ):Phase n:=
  if h:i<n then .run ⟨i,h⟩ (start (cs ⟨i,h⟩).kind) else .done
def sameLayout (H:Type):Layout (Alphabet (H:=H)) (Alphabet (H:=H)):=
  ⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def machine {n:ℕ} {H:Type} (cs:Fin n→Command H):Phase n→TM2.Stmt (Alphabet (H:=H)) (Phase n) Reg
  | .run i q=>relocate (sameLayout H) (.run i) (fun _=>after cs i) (GridInitCommand.machine (cs i) q)
  | .done=>.halt
def cfg {n:ℕ} {H:Type} (p:Option (Phase n)) (r:Reg) (s:H→List Bool):TM2.Cfg (Alphabet (H:=H)) (Phase n) Reg:=⟨p,r,owners s⟩
theorem command_run {n:ℕ} {H:Type} [DecidableEq H] (cs:Fin n→Command H) (i:Fin n) (s:H→List Bool)
    (he:s (cs i).dst=[]) (hv:valid (cs i).kind (s (cs i).src)):
    ∃ t≤2*(s (cs i).src).length+5,Ticks (TM2.step (machine cs)) t
      (cfg (some (atIndex cs i.val)) none s)
      (cfg (some (atIndex cs (i.val+1))) none (Function.update s (cs i).dst (GridInitCommand.value (cs i).kind (s (cs i).src)))):=by
  obtain ⟨t,ht,hc⟩:=GridInitCommand.encoded (cs i) s none he hv
  have hb:Related (sameLayout H) (Phase.run i) (fun _=>after cs i)
      (GridInitCommand.cfg (some (start (cs i).kind)) none s) (cfg (some (.run i (start (cs i).kind))) none s):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change (owners s k).map id=_;simp [GridInitCommand.cfg]
  obtain ⟨z,hz,hr,_⟩:=relocate_run (sameLayout H) (Phase.run i) (fun _=>after cs i)
    (GridInitCommand.machine (cs i)) (machine cs) (fun _=>rfl) hc hb
  have eq:z=cfg (some (after cs i)) none (Function.update s (cs i).dst (GridInitCommand.value (cs i).kind (s (cs i).src))):=by
    rcases z with ⟨p,v,stk⟩
    obtain ⟨hp,hv,hs⟩:=hr
    change p=some (after cs i) at hp;change v=none at hv;subst p;subst v;congr 1
    funext k;have hh:=congrFun hs k
    change (stk k).map id=owners (Function.update s (cs i).dst (GridInitCommand.value (cs i).kind (s (cs i).src))) k at hh
    simpa using hh
  rw [eq] at hz
  have hstart:atIndex cs i.val=.run i (start (cs i).kind):=by simp [atIndex,i.isLt]
  exact ⟨t,ht,by simpa [hstart,atIndex,after] using hz⟩
noncomputable def stage {n:ℕ} {H:Type} (cs:Fin n→Command H) (s z:H→List Bool) (i:ℕ) (k:H):List Bool:=
  by classical exact if ∃ j:Fin n,j.val < i ∧ (cs j).dst=k then z k else s k
theorem stage_zero {n:ℕ} {H:Type} (cs:Fin n→Command H) (s z:H→List Bool):stage cs s z 0=s:=by
  funext k;simp [stage]
theorem stage_dst {n:ℕ} {H:Type} (cs:Fin n→Command H) (s z:H→List Bool) (i:Fin n)
    (hi:Function.Injective (fun j=>(cs j).dst)):stage cs s z i.val (cs i).dst=s (cs i).dst:=by
  rw [stage,ite_eq_right];rintro ⟨j,hj,he⟩;have :=hi he;subst j;omega
theorem stage_src {n:ℕ} {H:Type} (cs:Fin n→Command H) (s z:H→List Bool) (i:Fin n)
    (hi:∀ j,(cs j).dst≠(cs i).src):stage cs s z i.val (cs i).src=s (cs i).src:=by
  rw [stage,ite_eq_right];rintro ⟨j,_,hj⟩;exact hi j hj
theorem stage_next {n:ℕ} {H:Type} [DecidableEq H] (cs:Fin n→Command H) (s z:H→List Bool) (i:Fin n):
    Function.update (stage cs s z i.val) (cs i).dst (z (cs i).dst)=stage cs s z (i.val+1):=by
  classical
  funext k;by_cases h:k=(cs i).dst
  · subst k;rw [Function.update_self,stage,ite_eq_left];exact ⟨i,by omega,rfl⟩
  · rw [Function.update_of_ne h];unfold stage
    congr 1
    apply propext
    constructor
    · rintro ⟨j,hj,he⟩;exact ⟨j,by omega,he⟩
    · rintro ⟨j,hj,he⟩;have hlt:j.val < i.val:=by
        by_contra hn;have hv:j.val=i.val:=by omega
        have eq:j=i:=Fin.ext hv
        subst j;exact h he.symm
      exact ⟨j,hlt,he⟩
theorem stage_final {n:ℕ} {H:Type} (cs:Fin n→Command H) (s z:H→List Bool)
    (hf:∀ k,(∀ i,(cs i).dst≠k)→s k=z k):stage cs s z n=z:=by
  classical
  funext k;by_cases h:∃i,(cs i).dst=k
  · obtain ⟨i,hi⟩:=h;rw [stage,ite_eq_left ⟨i,i.isLt,hi⟩]
  · rw [stage,ite_eq_right];· exact hf k (fun i he=>h ⟨i,he⟩)
    · rintro ⟨i,_,he⟩;exact h ⟨i,he⟩
theorem encoded_plan {n:ℕ} {H:Type} [DecidableEq H] (cs:Fin n→Command H) (s z:H→List Bool) (U:ℕ)
    (hd:Function.Injective (fun i=>(cs i).dst)) (hs:∀ i j,(cs j).dst≠(cs i).src)
    (he:∀ i,s (cs i).dst=[]) (hv:∀ i,valid (cs i).kind (s (cs i).src))
    (hg:∀ i,z (cs i).dst=GridInitCommand.value (cs i).kind (s (cs i).src))
    (hf:∀ k,(∀ i,(cs i).dst≠k)→s k=z k)
    (hu:∀ i,(s (cs i).src).length≤U):
    ∃ t≤n*(2*U+5)+1,Ticks (TM2.step (machine cs)) t (cfg (some (atIndex cs 0)) none s) (cfg none none z):=by
  have run (k:ℕ) (hk:k≤n):∃ t≤k*(2*U+5),Ticks (TM2.step (machine cs)) t
      (cfg (some (atIndex cs 0)) none s) (cfg (some (atIndex cs k)) none (stage cs s z k)):=by
    induction k with
    | zero=>exact ⟨0,by omega,by rw [stage_zero];exact .nil _⟩
    | succ k ih=>
      let i:Fin n:=⟨k,by omega⟩
      obtain ⟨t,ht,hc⟩:=ih (by omega)
      have hsrc:=stage_src cs s z i (hs i)
      obtain ⟨m,hm,hmrun⟩:=command_run cs i (stage cs s z k)
        ((stage_dst cs s z i hd).trans (he i)) (by rw [hsrc];exact hv i)
      rw [hsrc,←hg i,stage_next cs s z i] at hmrun
      rw [hsrc] at hm
      refine ⟨t+m,?_ ,ticks_join hc hmrun⟩
      rw [Nat.succ_mul];have :=hu i;omega
  obtain ⟨t,ht,hc⟩:=run n (by omega)
  rw [stage_final cs s z hf] at hc
  have hlast:atIndex cs n=.done:=by simp [atIndex]
  rw [hlast] at hc
  exact ⟨t+1,by omega,ticks_join hc (ticks_one rfl)⟩
end SharpSparseBases.Algorithm.Binary.GridInitPlan
