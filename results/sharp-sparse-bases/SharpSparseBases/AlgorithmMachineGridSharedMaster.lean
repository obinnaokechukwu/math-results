module
public import SharpSparseBases.AlgorithmMachineGridSharedTransfer
public import SharpSparseBases.AlgorithmMachineStackPrefixLink
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSharedMaster
open Turing ConditionalTM2 StackLinker GridSharedScore

abbrev Bank {n:ℕ} (K:Fin n→Type) (S:Type):=S⊕Sigma K
inductive Phase {n:ℕ} (Q:Fin n→Type)
  | run (i:Fin n) (p:Bool) (q:Q i)
  | done (p:Bool)
abbrev Reg:=Option Bool
def own {n:ℕ} (K:Fin n→Type) (i:Fin n):K i↪Sigma K:=
  ⟨Sigma.mk i,fun _ _ h=>by cases h;rfl⟩
def layout {n:ℕ} {K:Fin n→Type} {S:Type} (sel:∀i, Bool→K i→Option S)
    (hinj:∀i p k l j, sel i p k=some j→sel i p l=some j→k=l)
    (i:Fin n) (p:Bool):Layout (fun _:K i=>Bool) (fun _:Bank K S=>Bool):=
  sharedLayout (sel i p) (own K i) (hinj i p)
def next {n:ℕ} {Q:Fin n→Type} (start:∀i,Q i) (i:Fin n) (p:Bool):Phase Q:=
  if h:i.val+1<n then .run ⟨i.val+1,h⟩ p (start ⟨i.val+1,h⟩) else .done p
noncomputable def machine {n:ℕ} {K Q:Fin n→Type} {S:Type}
    [∀i,DecidableEq (K i)] [DecidableEq S]
    (sel:∀i,Bool→K i→Option S)
    (hinj:∀i p k l j,sel i p k=some j→sel i p l=some j→k=l)
    (start:∀i,Q i) (terminal:∀i,Q i→Option Bool)
    (child:∀i,Q i→TM2.Stmt (fun _:K i=>Bool) (Q i) Reg):
    Phase Q→TM2.Stmt (fun _:Bank K S=>Bool) (Phase Q) Reg:=by
  classical
  exact fun q=>match q with
  | .done _=>.halt
  | .run i p x=>match terminal i x with
    | some b=>.load (fun _=>none) (.goto fun _=>next start i (p ^^ b))
    | none=>relocate (layout sel hinj i p) (.run i p) (fun _=>.done p) (child i x)
def cfg {n:ℕ} {K Q:Fin n→Type} {S:Type} (q:Phase Q) (r:Reg) (s:Bank K S→List Bool):
    TM2.Cfg (fun _:Bank K S=>Bool) (Phase Q) Reg:=⟨some q,r,s⟩
theorem stage_run {n:ℕ} {K Q:Fin n→Type} {S:Type}
    [∀i,DecidableEq (K i)] [DecidableEq S]
    (sel:∀i,Bool→K i→Option S)
    (hinj:∀i p k l j,sel i p k=some j→sel i p l=some j→k=l)
    (start:∀i,Q i) (terminal:∀i,Q i→Option Bool)
    (child:∀i,Q i→TM2.Stmt (fun _:K i=>Bool) (Q i) Reg)
    (hhalt:∀i q b,terminal i q=some b→child i q=.halt)
    (i:Fin n) (p b:Bool) (q:Q i) (r r':Reg) (t:ℕ)
    (u v:K i→List Bool) (s:Bank K S→List Bool)
    (ht:terminal i q=some b)
    (hp:project (layout sel hinj i p) s=u)
    (hc:Ticks (TM2.step (child i)) t ⟨some (start i),r,u⟩ ⟨some q,r',v⟩):
    Ticks (TM2.step (machine sel hinj start terminal child)) (t+1)
      (cfg (.run i p (start i)) r s)
      (cfg (next start i (p ^^ b)) none (stageAfter (layout sel hinj i p) s v)):=by
  classical
  let e:=layout sel hinj i p
  have he:∀k,e.symbols k=Equiv.refl Bool:=fun _=>rfl
  have hRel:Related e (Phase.run i p) (fun _=>Phase.done p)
      (⟨some (start i),r,u⟩:TM2.Cfg (fun _:K i=>Bool) (Q i) Reg)
      (cfg (.run i p (start i)) r s):=⟨rfl,rfl,hp⟩
  obtain ⟨z,hz,hr,hframe⟩:=relocate_active_prefix e (Phase.run i p) (fun _=>Phase.done p)
    (child i) (machine sel hinj start terminal child) (fun x=>∃b,terminal i x=some b)
    (fun x hx=>by obtain ⟨b',hb'⟩:=hx;exact hhalt i x b' hb')
    (fun x hx=>by
      have hh:terminal i x=none:=by cases h:terminal i x with
        | none=>rfl
        | some b'=>exact False.elim (hx ⟨b',h⟩)
      simp [machine,hh,e])
    hc rfl hRel
  have eqz:z=cfg (.run i p q) r' (stageAfter e s v):=by
    rcases z with ⟨l,state,stk⟩
    obtain ⟨hl,hs,hp⟩:=hr
    change l=some (.run i p q) at hl
    change state=r' at hs
    subst l;subst state
    have h:=relocated_after e s stk v he hp hframe
    subst stk;rfl
  rw [eqz] at hz
  have hstep:TM2.step (machine sel hinj start terminal child)
      (cfg (.run i p q) r' (stageAfter e s v))=
      some (cfg (next start i (p ^^ b)) none (stageAfter e s v)):=by
    simp [TM2.step,cfg,machine,ht,TM2.stepAux]
  exact ticks_join hz (.cons hstep (.nil _))
end SharpSparseBases.Algorithm.Binary.GridSharedMaster
