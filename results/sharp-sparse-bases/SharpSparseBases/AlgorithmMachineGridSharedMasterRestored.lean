module
public import SharpSparseBases.AlgorithmMachineGridSharedMasterRun
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSharedMaster
open Turing ConditionalTM2 StackLinker GridSharedScore

-- Previously processed local banks are restored to their original
-- contents, not discarded or rebuilt by the control transition.
def ReadyRestored {n:ℕ} {K:Fin n→Type} {S:Type} (shared:S→List Bool)
    (locals:∀i,K i→List Bool) (s:Bank K S→List Bool):Prop:=
  (∀ j,s (.inl j)=shared j) ∧ ∀i k,s (.inr (own K i k))=locals i k
theorem restore_ready {n:ℕ} {K:Fin n→Type} {S:Type} (i:ℕ) (shared:S→List Bool)
    (locals:∀i,K i→List Bool) (s:Bank K S→List Bool) (h:ReadyRestored shared locals s):
    Ready i shared locals s:=⟨h.1,fun j _ k=>h.2 j k⟩
theorem initial_restored {n:ℕ} {K:Fin n→Type} {S:Type} (shared:S→List Bool) (locals:∀i,K i→List Bool):
    ReadyRestored shared locals (initial shared locals):=⟨fun _=>rfl,fun _ _=>rfl⟩
theorem restored_after {n:ℕ} {K:Fin n→Type} {S:Type}
    (sel:∀i,Bool→K i→Option S) (hinj:∀i p k l j,sel i p k=some j→sel i p l=some j→k=l)
    (i:Fin n) (p:Bool) (shared new:S→List Bool) (locals:∀i,K i→List Bool) (s:Bank K S→List Bool)
    (h:ReadyRestored shared locals s) (v:K i→List Bool)
    (cover:∀j,∃k,sel i p k=some j)
    (hs:∀k j,sel i p k=some j→v k=new j)
    (hl:∀k,sel i p k=none→v k=locals i k):
    ReadyRestored new locals (stageAfter (layout sel hinj i p) s v):=by
  constructor
  · exact (ready_after sel hinj i p shared new locals s (restore_ready i.val shared locals s h) v cover hs).1
  · intro j k
    by_cases e:j=i
    · subst j
      cases hk:sel i p k with
      | none=>
        have hh:(layout sel hinj i p).slot k=.inr (own K i k):=by simp [layout,sharedLayout,place,hk]
        rw [←hh,after_owner]
        exact hl k hk
      | some x=>
        rw [after_frame]
        · exact h.2 i k
        · intro l
          cases he:sel i p l with
          | some y=>simp [layout,sharedLayout,place,he]
          | none=>simp [layout,sharedLayout,place,he]
                  intro heq
                  have e: k=l:=heq
                  subst l
                  rw [hk] at he
                  contradiction
    · rw [after_frame]
      · exact h.2 j k
      · intro l
        cases he:sel i p l with
        | some x=>simp [layout,sharedLayout,place,he]
        | none=>simp [layout,sharedLayout,place,he]
                exact own_disj j i e k l

theorem all_stages_restored {n:ℕ} {K Q:Fin n→Type} {S:Type}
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
    (hrestore:∀i k,sel i (p i.val) k=none→v i k=locals i k)
    (htrace:∀i,∃t≤C,∃q r,terminal i q=some (flip i) ∧
      Ticks (TM2.step (child i)) t ⟨some (start i),none,u i⟩ ⟨some q,r,v i⟩)
    (hn:0<n):
    ∃t≤n*(C+1),∃s,ReadyRestored (shared n) locals s ∧
      Ticks (TM2.step (machine sel hinj start terminal child)) t
        (cfg (.run ⟨0,hn⟩ (p 0) (start ⟨0,hn⟩)) none (initial (shared 0) locals))
        (cfg (.done (p n)) none s):=by
  have hprefix (i:ℕ) (hi:i<n):∃t ≤ i*(C+1),∃s,ReadyRestored (shared i) locals s ∧
      Ticks (TM2.step (machine sel hinj start terminal child)) t
        (cfg (.run ⟨0,hn⟩ (p 0) (start ⟨0,hn⟩)) none (initial (shared 0) locals))
        (cfg (.run ⟨i,hi⟩ (p i) (start ⟨i,hi⟩)) none s):=by
    induction i with
    | zero=>exact ⟨0,by simp,_,initial_restored _ _,.nil _⟩
    | succ i ih=>
      let j:Fin n:=⟨i,by omega⟩
      obtain ⟨t,ht,s,hready,hrun⟩:=ih j.isLt
      obtain ⟨k,hk,q,r,hterm,hc⟩:=htrace j
      have hp:=ready_project sel hinj j (p i) (shared i) locals s (restore_ready j.val _ _ _ hready) (u j) (hin j) (hlocal j)
      have hstep:=stage_run sel hinj start terminal child hhalt j (p i) (flip j) q none r k (u j) (v j) s hterm hp hc
      have hf:=restored_after sel hinj j (p i) (shared i) (shared (i+1)) locals s hready (v j) (cover j) (hout j) (hrestore j)
      have he:p (i+1)=(p i ^^ flip j):=hflip j
      rw [←he] at hstep
      have hnext:next start j (p (i+1))=.run ⟨i+1,hi⟩ (p (i+1)) (start ⟨i+1,hi⟩):=by simp [next,j,hi]
      rw [hnext] at hstep
      exact ⟨t+(k+1),by rw [Nat.succ_mul];omega,_,hf,ticks_join hrun hstep⟩
  let j:Fin n:=⟨n-1,by omega⟩
  obtain ⟨t,ht,s,hready,hrun⟩:=hprefix j.val j.isLt
  obtain ⟨k,hk,q,r,hterm,hc⟩:=htrace j
  have hp:=ready_project sel hinj j (p j.val) (shared j.val) locals s (restore_ready j.val _ _ _ hready) (u j) (hin j) (hlocal j)
  have hstep:=stage_run sel hinj start terminal child hhalt j (p j.val) (flip j) q none r k (u j) (v j) s hterm hp hc
  have hf:=restored_after sel hinj j (p j.val) (shared j.val) (shared (j.val+1)) locals s hready (v j) (cover j) (hout j) (hrestore j)
  have he:j.val+1=n:=by dsimp [j];omega
  have hflip':p n=(p j.val ^^ flip j):=(congrArg p he.symm).trans (hflip j)
  rw [←hflip'] at hstep
  have hnext:next start j (p n)=.done (p n):=by simp [next,he]
  rw [hnext] at hstep
  have hf':ReadyRestored (shared n) locals (stageAfter (layout sel hinj j (p j.val)) s (v j)):=by
    simpa only [he] using hf
  have hmul:j.val*(C+1)+(C+1)=n*(C+1):=by simpa [Nat.add_mul] using congrArg (fun x=>x*(C+1)) he
  exact ⟨t+(k+1),by omega,_,hf',ticks_join hrun hstep⟩
end SharpSparseBases.Algorithm.Binary.GridSharedMaster
