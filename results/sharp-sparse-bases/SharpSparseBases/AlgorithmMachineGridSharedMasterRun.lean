module
public import SharpSparseBases.AlgorithmMachineGridSharedMaster
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSharedMaster
open Turing ConditionalTM2 StackLinker GridSharedScore
theorem own_disj {n:ℕ} {K:Fin n→Type} (i j:Fin n) (h:i≠j) (x:K i) (y:K j):
    own K i x≠own K j y:=fun he=>h (congrArg Sigma.fst he)
def initial {n:ℕ} {K:Fin n→Type} {S:Type} (shared:S→List Bool) (locals:∀i,K i→List Bool):
    Bank K S→List Bool
  | .inl j=>shared j
  | .inr q=>locals q.1 q.2
def Ready {n:ℕ} {K:Fin n→Type} {S:Type} (i:ℕ) (shared:S→List Bool)
    (locals:∀i,K i→List Bool) (s:Bank K S→List Bool):Prop:=
  (∀j,s (.inl j)=shared j) ∧ ∀j:Fin n,i≤j.val→∀k:K j,s (.inr (own K j k))=locals j k
theorem initial_ready {n:ℕ} {K:Fin n→Type} {S:Type} (shared:S→List Bool) (locals:∀i,K i→List Bool):
    Ready 0 shared locals (initial shared locals):=by constructor <;> intros <;> rfl
theorem ready_project {n:ℕ} {K:Fin n→Type} {S:Type}
    (sel:∀i,Bool→K i→Option S) (hinj:∀i p k l j,sel i p k=some j→sel i p l=some j→k=l)
    (i:Fin n) (p:Bool) (shared:S→List Bool) (locals:∀i,K i→List Bool) (s:Bank K S→List Bool)
    (h:Ready i.val shared locals s) (u:K i→List Bool)
    (hs:∀k j,sel i p k=some j→u k=shared j)
    (hl:∀k,sel i p k=none→u k=locals i k):
    project (layout sel hinj i p) s=u:=by
  apply shared_project
  intro k
  cases he:sel i p k with
  | some j=>exact (h.1 j).trans (hs k j he).symm
  | none=>exact (h.2 i le_rfl k).trans (hl k he).symm
theorem ready_after {n:ℕ} {K:Fin n→Type} {S:Type}
    (sel:∀i,Bool→K i→Option S) (hinj:∀i p k l j,sel i p k=some j→sel i p l=some j→k=l)
    (i:Fin n) (p:Bool) (shared new:S→List Bool) (locals:∀i,K i→List Bool) (s:Bank K S→List Bool)
    (h:Ready i.val shared locals s) (v:K i→List Bool)
    (cover:∀j,∃k,sel i p k=some j)
    (hs:∀k j,sel i p k=some j→v k=new j):
    Ready (i.val+1) new locals (stageAfter (layout sel hinj i p) s v):=by
  constructor
  · intro j
    obtain ⟨k,hk⟩:=cover j
    have hh:(layout sel hinj i p).slot k=.inl j:=by simp [layout,sharedLayout,place,hk]
    rw [←hh,after_owner]
    exact hs k j hk
  · intro j hj k
    rw [after_frame]
    · exact h.2 j (by omega) k
    · intro l
      cases he:sel i p l with
      | none=>simp [layout,sharedLayout,place,he]
              exact own_disj j i (by intro e;subst j;omega) k l
      | some x=>simp [layout,sharedLayout,place,he]

theorem all_stages {n:ℕ} {K Q:Fin n→Type} {S:Type}
    [∀i,DecidableEq (K i)] [DecidableEq S]
    (sel:∀i,Bool→K i→Option S)
    (hinj:∀i p k l j,sel i p k=some j→sel i p l=some j→k=l)
    (start:∀i,Q i) (terminal:∀i,Q i→Option Bool)
    (child:∀i,Q i→TM2.Stmt (fun _:K i=>Bool) (Q i) Reg)
    (hhalt:∀i q b,terminal i q=some b→child i q=.halt)
    (u v:∀i,K i→List Bool) (shared:ℕ→S→List Bool) (locals:∀i,K i→List Bool)
    (p:ℕ→Bool) (flip:Fin n→Bool) (hflip:∀i,p (i.val+1)=(p i.val ^^ flip i))
    (C:ℕ) (cover:∀i j,∃k,sel i (p i.val) k=some j)
    (hin:∀i k j,sel i (p i.val) k=some j→u i k=shared i.val j)
    (hlocal:∀i k,sel i (p i.val) k=none→u i k=locals i k)
    (hout:∀i k j,sel i (p i.val) k=some j→v i k=shared (i.val+1) j)
    (htrace:∀i,∃t≤C,∃q r,terminal i q=some (flip i) ∧
      Ticks (TM2.step (child i)) t ⟨some (start i),none,u i⟩ ⟨some q,r,v i⟩)
    (hn:0<n):
    ∃t≤n*(C+1),∃s,Ready n (shared n) locals s ∧
      Ticks (TM2.step (machine sel hinj start terminal child)) t
        (cfg (.run ⟨0,hn⟩ (p 0) (start ⟨0,hn⟩)) none (initial (shared 0) locals))
        (cfg (.done (p n)) none s):=by
  have hprefix (i:ℕ) (hi:i<n):∃t ≤ i*(C+1),∃s,Ready i (shared i) locals s ∧
      Ticks (TM2.step (machine sel hinj start terminal child)) t
        (cfg (.run ⟨0,hn⟩ (p 0) (start ⟨0,hn⟩)) none (initial (shared 0) locals))
        (cfg (.run ⟨i,hi⟩ (p i) (start ⟨i,hi⟩)) none s):=by
    induction i with
    | zero=>exact ⟨0,by simp,_,initial_ready _ _,.nil _⟩
    | succ i ih=>
      let j:Fin n:=⟨i,by omega⟩
      obtain ⟨t,ht,s,hready,hrun⟩:=ih j.isLt
      obtain ⟨k,hk,q,r,hterm,hc⟩:=htrace j
      have hp:=ready_project sel hinj j (p i) (shared i) locals s hready (u j) (hin j) (hlocal j)
      have hstep:=stage_run sel hinj start terminal child hhalt j (p i) (flip j) q none r k (u j) (v j) s hterm hp hc
      have hf:=ready_after sel hinj j (p i) (shared i) (shared (i+1)) locals s hready (v j) (cover j) (hout j)
      have he:p (i+1)=(p i ^^ flip j):=hflip j
      rw [←he] at hstep
      have hnext:next start j (p (i+1))=.run ⟨i+1,hi⟩ (p (i+1)) (start ⟨i+1,hi⟩):=by simp [next,j,hi]
      rw [hnext] at hstep
      exact ⟨t+(k+1),by rw [Nat.succ_mul];omega,_,hf,ticks_join hrun hstep⟩
  let j:Fin n:=⟨n-1,by omega⟩
  obtain ⟨t,ht,s,hready,hrun⟩:=hprefix j.val j.isLt
  obtain ⟨k,hk,q,r,hterm,hc⟩:=htrace j
  have hp:=ready_project sel hinj j (p j.val) (shared j.val) locals s hready (u j) (hin j) (hlocal j)
  have hstep:=stage_run sel hinj start terminal child hhalt j (p j.val) (flip j) q none r k (u j) (v j) s hterm hp hc
  have hf:=ready_after sel hinj j (p j.val) (shared j.val) (shared (j.val+1)) locals s hready (v j) (cover j) (hout j)
  have he:j.val+1=n:=by dsimp [j];omega
  have hflip':p n=(p j.val ^^ flip j):=(congrArg p he.symm).trans (hflip j)
  rw [←hflip'] at hstep
  have hnext:next start j (p n)=.done (p n):=by simp [next,he]
  rw [hnext] at hstep
  rw [he] at hf
  have hmul:j.val*(C+1)+(C+1)=n*(C+1):=by simpa [Nat.add_mul] using congrArg (fun x=>x*(C+1)) he
  exact ⟨t+(k+1),by omega,_,hf,ticks_join hrun hstep⟩
end SharpSparseBases.Algorithm.Binary.GridSharedMaster
