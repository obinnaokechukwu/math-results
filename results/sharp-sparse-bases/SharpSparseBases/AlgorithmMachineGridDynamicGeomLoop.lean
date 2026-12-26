module
public import SharpSparseBases.AlgorithmMachineGridGeometryPrefix
public import SharpSparseBases.AlgorithmMachineGridCycleHalt
public import SharpSparseBases.AlgorithmMachineGridIterationRun
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridDynamicGeomLoop
open Turing ConditionalTM2 StackLinker GridDynamicOwners
abbrev Bank (d J M:ℕ) (G:Type):=GridGeometryAlias.Bank d J M G
abbrev Alphabet {d J M:ℕ} {G:Type} (_:Bank d J M G):=Bool
abbrev Reg:=Option Bool
inductive PhaseN (d J P M D:ℕ) (GP:Type)
  | geom (parity:Bool) (q:GridGeometryAlias.PrefixPhase GP)
  | enter (parity flag:Bool)
  | work (parity flag:Bool) (q:GridJobIteration.PhaseN d J P M D)
  | after (parity overflowFlag:Bool)
  | done (parity:Bool)
abbrev Phase (d J P M:ℕ) (GP:Type):=PhaseN d J P M (Fintype.card (FiniteDrain.Scratch (GridJobRearm.keep (d:=d) (J:=J) (M:=M)))) GP
abbrev Cfg (d J P M:ℕ) (G GP:Type):=TM2.Cfg (Alphabet (d:=d) (J:=J) (M:=M) (G:=G)) (Phase d J P M GP) Reg
abbrev Stmt (d J P M:ℕ) (G GP:Type):=TM2.Stmt (Alphabet (d:=d) (J:=J) (M:=M) (G:=G)) (Phase d J P M GP) Reg
def geomLayout (d J M:ℕ) (G:Type):Layout (GridGeometryAlias.Alphabet (d:=d) (J:=J) (M:=M) (G:=G)) (Alphabet (d:=d) (J:=J) (M:=M) (G:=G)):=
  ⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def workLayout (d J M:ℕ) (G:Type):Layout (GridJobIteration.Alphabet (d:=d) (J:=J) (M:=M)) (Alphabet (d:=d) (J:=J) (M:=M) (G:=G)):=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine {d J M P:ℕ} {G GP:Type} (which:G→Option (Fin M))
    (hinj:∀i j k,which i=some k→which j=some k→i=j)
    (gm:GP→TM2.Stmt (fun _ : G=>Bool) GP Reg) (gs:GP)
    (rt:Fin (J*K d)→Fin M) (hj:0<J) (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign:Bool):
    Phase d J P M GP→Stmt d J P M G GP
  | .geom b q=>relocate (geomLayout d J M G) (.geom b) (fun v=>.enter b (v.getD false)) (GridGeometryAlias.prefixMachine which hinj gm q)
  | .enter b flag=>.load (fun _=>none) (.goto fun _=>.work b flag (.job b (GridJobIteration.jobStart d J P)))
  | .work b flag q=>relocate (workLayout d J M G) (.work b flag) (fun v=>.after (!b) (v.getD true)) (GridJobIteration.cycleMachine rt hj flag pairs mode sign q)
  | .after b overflowFlag=>.load (fun _=>none) (.goto fun _=>if overflowFlag then .done b else .geom b (.run gs))
  | .done _=>.halt
def cfg {d J P M:ℕ} {G GP:Type} (p:Option (Phase d J P M GP)) (r:Reg)
    (which:G→Option (Fin M)) (par:GridJobIteration.Bank d J M→List Bool) (scratch:G→List Bool):Cfg d J P M G GP:=
  ⟨p,r,GridGeometryAlias.owners par which scratch⟩

theorem geom_run {d J P M:ℕ} {G GP:Type} [DecidableEq G] (which:G→Option (Fin M))
    (hinj:∀i j k,which i=some k→which j=some k→i=j)
    (gm:GP→TM2.Stmt (fun _ : G=>Bool) GP Reg) (gs:GP)
    (rt:Fin (J*K d)→Fin M) (hj:0<J) (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign b flag:Bool)
    (par:GridJobIteration.Bank d J M→List Bool) (scratch:G→List Bool) (t:ℕ)
    (hc:Ticks (TM2.step (GridGeometryAlias.prefixMachine which hinj gm)) t
      (GridGeometryAlias.cfg (some (.run gs)) none par which scratch)
      (GridGeometryAlias.cfg none (some flag) par which scratch)):
    Ticks (TM2.step (machine which hinj gm gs rt hj pairs mode sign)) (t+1)
      (cfg (some (.geom b (.run gs))) none which par scratch)
      (cfg (some (.work b flag (.job b (GridJobIteration.jobStart d J P)))) none which par scratch):=by
  have hb:Related (geomLayout d J M G) (.geom b) (fun r=>.enter b (r.getD false))
      (GridGeometryAlias.cfg (some (.run gs)) none par which scratch)
      (cfg (P:=P) (some (.geom b (.run gs))) none which par scratch):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (GridGeometryAlias.owners par which scratch k).map id=_
    simp [GridGeometryAlias.cfg]
  obtain ⟨z,hz,hr,_⟩:=relocate_run (geomLayout d J M G) (.geom b) (fun r=>.enter b (r.getD false))
    (GridGeometryAlias.prefixMachine which hinj gm) (machine which hinj gm gs rt hj pairs mode sign) (fun _=>rfl) hc hb
  have he:z=cfg (P:=P) (some (.enter b flag)) (some flag) which par scratch:=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (.enter b flag) at hp;change v=some flag at hv
    subst p;subst v;congr 1;funext k
    have hh:=congrFun hpr k
    change (st k).map id=GridGeometryAlias.owners par which scratch k at hh
    simpa using hh
  have hreset:TM2.step (machine which hinj gm gs rt hj pairs mode sign)
      (cfg (some (.enter b flag)) (some flag) which par scratch)=
      some (cfg (some (.work b flag (.job b (GridJobIteration.jobStart d J P)))) none which par scratch):=rfl
  exact ticks_join (he ▸ hz) (ticks_one hreset)

theorem work_run {d J P M:ℕ} {G GP:Type} [DecidableEq G] (which:G→Option (Fin M))
    (hinj:∀i j k,which i=some k→which j=some k→i=j)
    (gm:GP→TM2.Stmt (fun _ : G=>Bool) GP Reg) (gs:GP)
    (rt:Fin (J*K d)→Fin M) (hj:0<J) (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign b flag overflowFlag:Bool)
    (par0 par1:GridJobIteration.Bank d J M→List Bool) (scratch:G→List Bool) (t:ℕ)
    (hc:Ticks (TM2.step (GridJobIteration.cycleMachine rt hj flag pairs mode sign)) t
      ⟨some (.job b (GridJobIteration.jobStart d J P)),none,par0⟩
      ⟨none,some overflowFlag,par1⟩):
    Ticks (TM2.step (machine which hinj gm gs rt hj pairs mode sign)) (t+1)
      (cfg (some (.work b flag (.job b (GridJobIteration.jobStart d J P)))) none which par0 scratch)
      (cfg (some (if overflowFlag then .done (!b) else .geom (!b) (.run gs))) none which par1 scratch):=by
  have hb:Related (workLayout d J M G) (PhaseN.work (GP:=GP) b flag) (fun v=>.after (!b) (v.getD true))
      (⟨some (.job b (GridJobIteration.jobStart d J P)),none,par0⟩:GridJobIteration.Cfg d J P M)
      (cfg (some (.work b flag (.job b (GridJobIteration.jobStart d J P)))) none which par0 scratch):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (par0 k).map id=par0 k;simp
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (workLayout d J M G) (.work b flag) (fun v=>.after (!b) (v.getD true))
    (GridJobIteration.cycleMachine rt hj flag pairs mode sign) (machine which hinj gm gs rt hj pairs mode sign) (fun _=>rfl) hc hb
  have he:z=cfg (P:=P) (some (.after (!b) overflowFlag)) (some overflowFlag) which par1 scratch:=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (.after (!b) overflowFlag) at hp;change v=some overflowFlag at hv
    subst p;subst v;congr 1;funext k
    cases k with
    | inl k=>have hh:=congrFun hpr k
             change (st (.inl k)).map id=par1 k at hh
             simpa [GridGeometryAlias.owners] using hh
    | inr k=>exact hf (.inr k) (by intro i;simp [workLayout])
  have hreset:TM2.step (machine which hinj gm gs rt hj pairs mode sign)
      (cfg (some (.after (!b) overflowFlag)) (some overflowFlag) which par1 scratch)=
      some (cfg (some (if overflowFlag then .done (!b) else .geom (!b) (.run gs))) none which par1 scratch):=rfl
  exact ticks_join (he ▸ hz) (ticks_one hreset)
theorem run_all {d J P M:ℕ} {G GP:Type} [DecidableEq G] (which:G→Option (Fin M))
    (hinj:∀i j k,which i=some k→which j=some k→i=j)
    (gm:GP→TM2.Stmt (fun _ : G=>Bool) GP Reg) (gs:GP)
    (rt:Fin (J*K d)→Fin M) (hj:0<J)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign:Bool)
    (frame:ℕ→GridJobIteration.Bank d J M→List Bool) (scratch:G→List Bool) (C W:ℕ) (hC:0<C)
    (hCycle:∀ i,i<C→∃ t≤W,
      Ticks (TM2.step (machine which hinj gm gs rt hj pairs mode sign)) t
        (cfg (some (.geom (GridJobIteration.parityAt i) (.run gs))) none which (frame i) scratch)
        (cfg (some (if i+1=C then .done (GridJobIteration.parityAt (i+1)) else .geom (GridJobIteration.parityAt (i+1)) (.run gs)))
          none which (frame (i+1)) scratch)):
    ∃ t≤C*W+1,
      Ticks (TM2.step (machine which hinj gm gs rt hj pairs mode sign)) t
        (cfg (some (.geom false (.run gs))) none which (frame 0) scratch)
        (cfg none none which (frame C) scratch):=by
  have hpref (i:ℕ) (h:i<C):∃ t ≤ i*W,
      Ticks (TM2.step (machine which hinj gm gs rt hj pairs mode sign)) t
        (cfg (some (.geom false (.run gs))) none which (frame 0) scratch)
        (cfg (some (.geom (GridJobIteration.parityAt i) (.run gs))) none which (frame i) scratch):=by
    induction i with
    | zero=>exact ⟨0,by simp,.nil _⟩
    | succ i ih=>
      obtain ⟨t,ht,h₁⟩:=ih (by omega)
      obtain ⟨u,hu,h₂⟩:=hCycle i (by omega)
      rw [ite_eq_right (by omega :i+1≠C)] at h₂
      exact ⟨t+u,by rw [Nat.succ_mul];omega,ticks_join h₁ h₂⟩
  obtain ⟨t,ht,h₁⟩:=hpref (C-1) (by omega)
  obtain ⟨u,hu,h₂⟩:=hCycle (C-1) (by omega)
  have e:C-1+1=C:=by omega
  rw [e,ite_eq_left rfl] at h₂
  have h₃:TM2.step (machine which hinj gm gs rt hj pairs mode sign) (cfg (some (.done (GridJobIteration.parityAt C))) none which (frame C) scratch)=
      some (cfg none none which (frame C) scratch):=rfl
  have hh:(C-1)*W+W=C*W:=by simpa [Nat.add_mul] using congrArg (fun n=>n*W) e
  exact ⟨t+u+1,by omega,ticks_join (ticks_join h₁ h₂) (ticks_one h₃)⟩
end SharpSparseBases.Algorithm.Binary.GridDynamicGeomLoop
