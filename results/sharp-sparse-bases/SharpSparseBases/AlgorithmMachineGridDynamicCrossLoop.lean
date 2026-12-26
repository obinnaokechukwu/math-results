module
public import SharpSparseBases.AlgorithmMachineGridCrossPrefix
public import SharpSparseBases.AlgorithmMachineGridCrossGuardAlias
public import SharpSparseBases.AlgorithmMachineGridCycleHaltSource
public import SharpSparseBases.AlgorithmMachineGridIterationRun
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridDynamicCrossLoop
open Turing ConditionalTM2 StackLinker GridJobs GridDynamicOwners GridGeometryAlias
abbrev M (d a:ℕ):ℕ:=2+a*(d+(d+1))
abbrev J (a:ℕ):ℕ:=a*2
abbrev G (a:ℕ):Type:=GridDistinctLoop.Bank (J a)
abbrev GP (a:ℕ):Type:=GridDistinctLoop.Phase (Fintype.card (allDistinctPair (J a)))
abbrev Bank (d a:ℕ):=GridCrossGuardAlias.Bank d a (G a)
abbrev Alphabet {d a:ℕ} (_:Bank d a):=Bool
abbrev Reg:=Option Bool
inductive PhaseN (d a P D Q:ℕ)
  | geom (parity:Bool) (q:GridGeometryAlias.PrefixPhase (GridDistinctLoop.Phase Q))
  | guard (parity geom:Bool) (q:GridCrossMode.Phase)
  | enter (parity geom vanish:Bool)
  | work (parity geom vanish:Bool) (q:GridJobIteration.PhaseN d (J a) P (M d a) D)
  | after (parity overflowFlag:Bool)
  | done (parity:Bool)
abbrev Phase (d a P:ℕ):=PhaseN d a P (Fintype.card (FiniteDrain.Scratch (GridJobRearm.keep (d:=d) (J:=J a) (M:=M d a))))
  (Fintype.card (allDistinctPair (J a)))
abbrev Cfg (d a P:ℕ):=TM2.Cfg (Alphabet (d:=d) (a:=a)) (Phase d a P) Reg
abbrev Stmt (d a P:ℕ):=TM2.Stmt (Alphabet (d:=d) (a:=a)) (Phase d a P) Reg
def geomLayout (d a:ℕ):Layout (GridGeometryAlias.Alphabet (d:=d) (J:=J a) (M:=M d a) (G:=G a)) (Alphabet (d:=d) (a:=a)):=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def workLayout (d a:ℕ):Layout (GridJobIteration.Alphabet (d:=d) (J:=J a) (M:=M d a)) (Alphabet (d:=d) (a:=a)):=
  ⟨⟨fun i=>.inl (.inl i),fun _ _ h=>Sum.inl.inj (Sum.inl.inj h)⟩,fun _=>Equiv.refl Bool⟩
def gs (a:ℕ):GP a:=GridDistinctLoop.start (Fintype.card (allDistinctPair (J a)))
def mode (vanish:Bool):GridAtomScale.Mode:=if vanish then .vanish else .cross
noncomputable def machine {d a P:ℕ} (axis:Fin d) (hj:0<J a) (pairs:Fin P→GridPairLoop.Pair (L d (J a))):
    Phase d a P→Stmt d a P
  | .geom b q=>relocate (geomLayout d a) (.geom b) (fun v=>.guard b (v.getD false) (.eq .left))
      (GridGeometryAlias.prefixMachine (crossWhich axis) (crossWhich_inj axis) (GridDistinctLoop.machine (distinctPairs (J a))) q)
  | .guard b geom q=>relocate (GridCrossGuardAlias.layout d a (G a)) (.guard b geom) (fun v=>.enter b geom (v.getD false))
      (GridCrossMode.machine q)
  | .enter b geom vanish=>.load (fun _=>none) (.goto fun _=>.work b geom vanish (.job b (GridJobIteration.jobStart d (J a) P)))
  | .work b geom vanish q=>relocate (workLayout d a) (.work b geom vanish) (fun v=>.after (!b) (v.getD true))
      (GridJobIteration.cycleMachine (crossRoute d a) hj geom pairs (mode vanish) vanish q)
  | .after b overflowFlag=>.load (fun _=>none) (.goto fun _=>if overflowFlag then .done b else .geom b (.run (gs a)))
  | .done _=>.halt
def cfg {d a P:ℕ} (p:Option (Phase d a P)) (r:Reg) (axis:Fin d)
    (par:GridJobIteration.Bank d (J a) (M d a)→List Bool):Cfg d a P:=
  ⟨p,r,GridCrossGuardAlias.owners (GridGeometryAlias.owners par (crossWhich axis) (fun _=>[]))⟩

theorem geom_run {d a P:ℕ} (axis:Fin d) (hj:0<J a) (pairs:Fin P→GridPairLoop.Pair (L d (J a)))
    (b flag:Bool) (par:GridJobIteration.Bank d (J a) (M d a)→List Bool) (t:ℕ)
    (hc:Ticks (TM2.step (GridGeometryAlias.prefixMachine (crossWhich axis) (crossWhich_inj axis) (GridDistinctLoop.machine (distinctPairs (J a))))) t
      (GridGeometryAlias.cfg (some (.run (gs a))) none par (crossWhich axis) (fun _=>[]))
      (GridGeometryAlias.cfg none (some flag) par (crossWhich axis) (fun _=>[]))):
    Ticks (TM2.step (machine axis hj pairs)) t
      (cfg (some (.geom b (.run (gs a)))) none axis par)
      (cfg (some (.guard b flag (.eq .left))) (some flag) axis par):=by
  have hb:Related (geomLayout d a) (.geom b) (fun v=>.guard b (v.getD false) (.eq .left))
      (GridGeometryAlias.cfg (some (.run (gs a))) none par (crossWhich axis) (fun _=>[]))
      (cfg (P:=P) (some (.geom b (.run (gs a)))) none axis par):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (GridGeometryAlias.owners par (crossWhich axis) (fun _=>[]) k).map id=_
    simp [GridGeometryAlias.cfg]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (geomLayout d a) (.geom b) (fun v=>.guard b (v.getD false) (.eq .left))
    (GridGeometryAlias.prefixMachine (crossWhich axis) (crossWhich_inj axis) (GridDistinctLoop.machine (distinctPairs (J a))))
    (machine axis hj pairs) (fun _=>rfl) hc hb
  have he:z=cfg (P:=P) (some (.guard b flag (.eq .left))) (some flag) axis par:=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (.guard b flag (.eq .left)) at hp;change v=some flag at hv
    subst p;subst v;congr 1;funext k
    cases k with
    | inl k=>have hh:=congrFun hpr k
             change (st (.inl k)).map id=GridGeometryAlias.owners par (crossWhich axis) (fun _=>[]) k at hh
             simpa [GridCrossGuardAlias.owners] using hh
    | inr k=>exact hf (.inr k) (by intro i;simp [geomLayout])
  exact he ▸ hz

theorem guard_run {d a P:ℕ} (axis:Fin d) (hj:0<J a) (pairs:Fin P→GridPairLoop.Pair (L d (J a)))
    (b geom vanish:Bool) (par:GridJobIteration.Bank d (J a) (M d a)→List Bool) (t:ℕ)
    (w B x y:ℕ)
    (hx:par (cursorSlot (Fin.castAdd (a*(d+(d+1))) (0:Fin 2)))=RowLookup.tokens x)
    (hy:par (cursorSlot (Fin.castAdd (a*(d+(d+1))) (1:Fin 2)))=RowLookup.tokens y)
    (hB:par (.inl (.inr (.inl (.inl .B))))=bits w B)
    (hc:Ticks (TM2.step GridCrossMode.machine) t (GridCrossMode.cfg (some (.eq .left)) (some geom) x y w B)
      (GridCrossMode.cfg none (some vanish) x y w B)):
    Ticks (TM2.step (machine axis hj pairs)) (t+1)
      (cfg (some (.guard b geom (.eq .left))) (some geom) axis par)
      (cfg (some (.work b geom vanish (.job b (GridJobIteration.jobStart d (J a) P)))) none axis par):=by
  let pp:=GridGeometryAlias.owners par (crossWhich axis) (fun _=>[])
  have proj:=GridCrossGuardAlias.projection pp x y w B hx hy hB
  have hb:Related (GridCrossGuardAlias.layout d a (G a)) (.guard b geom) (fun v=>.enter b geom (v.getD false))
      (GridCrossMode.cfg (some (.eq .left)) (some geom) x y w B)
      (cfg (P:=P) (some (.guard b geom (.eq .left))) (some geom) axis par):=by
    refine ⟨rfl,rfl,?_⟩
    exact proj
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (GridCrossGuardAlias.layout d a (G a)) (.guard b geom) (fun v=>.enter b geom (v.getD false))
    GridCrossMode.machine (machine axis hj pairs) (fun _=>rfl) hc hb
  have he:z=cfg (P:=P) (some (.enter b geom vanish)) (some vanish) axis par:=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (.enter b geom vanish) at hp;change v=some vanish at hv
    subst p;subst v;congr 1;funext k
    have H (j:GridCrossMode.Bank):st (GridCrossGuardAlias.slot j)=GridCrossGuardAlias.owners pp (GridCrossGuardAlias.slot j):=by
      have hh:=congrFun hpr j
      change project (GridCrossGuardAlias.layout d a (G a)) st j=GridCrossMode.owners x y w B j at hh
      rw [←proj] at hh
      change (st (GridCrossGuardAlias.slot j)).map id=(GridCrossGuardAlias.owners pp (GridCrossGuardAlias.slot j)).map id at hh
      simpa using hh
    classical
    by_cases hk:∃j,k=GridCrossGuardAlias.slot j
    · obtain ⟨j,rfl⟩:=hk;exact H j
    · exact hf k (fun j e=>hk ⟨j,e⟩)
  have hreset:TM2.step (machine axis hj pairs) (cfg (some (.enter b geom vanish)) (some vanish) axis par)=
    some (cfg (some (.work b geom vanish (.job b (GridJobIteration.jobStart d (J a) P)))) none axis par):=rfl
  exact ticks_join (he ▸ hz) (ticks_one hreset)

theorem work_run {d a P:ℕ} (axis:Fin d) (hj:0<J a) (pairs:Fin P→GridPairLoop.Pair (L d (J a)))
    (b geom vanish overflowFlag:Bool) (par0 par1:GridJobIteration.Bank d (J a) (M d a)→List Bool) (t:ℕ)
    (hc:Ticks (TM2.step (GridJobIteration.cycleMachine (crossRoute d a) hj geom pairs (mode vanish) vanish)) t
      ⟨some (.job b (GridJobIteration.jobStart d (J a) P)),none,par0⟩ ⟨none,some overflowFlag,par1⟩):
    Ticks (TM2.step (machine axis hj pairs)) (t+1)
      (cfg (some (.work b geom vanish (.job b (GridJobIteration.jobStart d (J a) P)))) none axis par0)
      (cfg (some (if overflowFlag then .done (!b) else .geom (!b) (.run (gs a)))) none axis par1):=by
  have hb:Related (workLayout d a) (.work b geom vanish) (fun v=>.after (!b) (v.getD true))
      (⟨some (.job b (GridJobIteration.jobStart d (J a) P)),none,par0⟩:GridJobIteration.Cfg d (J a) P (M d a))
      (cfg (some (.work b geom vanish (.job b (GridJobIteration.jobStart d (J a) P)))) none axis par0):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (par0 k).map id=par0 k;simp
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (workLayout d a) (.work b geom vanish) (fun v=>.after (!b) (v.getD true))
    (GridJobIteration.cycleMachine (crossRoute d a) hj geom pairs (mode vanish) vanish) (machine axis hj pairs) (fun _=>rfl) hc hb
  have he:z=cfg (P:=P) (some (.after (!b) overflowFlag)) (some overflowFlag) axis par1:=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (.after (!b) overflowFlag) at hp;change v=some overflowFlag at hv
    subst p;subst v;congr 1;funext k
    cases k with
    | inl k=>cases k with
      | inl k=>have hh:=congrFun hpr k;change (st (.inl (.inl k))).map id=par1 k at hh;simpa [GridCrossGuardAlias.owners,GridGeometryAlias.owners] using hh
      | inr k=>exact hf (.inl (.inr k)) (by intro i;change Sum.inl (Sum.inr k) ≠ Sum.inl (Sum.inl i);simp)
    | inr k=>exact hf (.inr k) (by intro i;simp [workLayout])
  have hreset:TM2.step (machine axis hj pairs) (cfg (some (.after (!b) overflowFlag)) (some overflowFlag) axis par1)=
    some (cfg (some (if overflowFlag then .done (!b) else .geom (!b) (.run (gs a)))) none axis par1):=rfl
  exact ticks_join (he ▸ hz) (ticks_one hreset)
theorem run_all {d a P:ℕ} (axis:Fin d) (hj:0<J a) (pairs:Fin P→GridPairLoop.Pair (L d (J a)))
    (frame:ℕ→GridJobIteration.Bank d (J a) (M d a)→List Bool) (C W:ℕ) (hC:0<C)
    (hCycle:∀ i,i<C→∃ t≤W,
      Ticks (TM2.step (machine axis hj pairs)) t
        (cfg (some (.geom (GridJobIteration.parityAt i) (.run (gs a)))) none axis (frame i))
        (cfg (some (if i+1=C then .done (GridJobIteration.parityAt (i+1)) else .geom (GridJobIteration.parityAt (i+1)) (.run (gs a))))
          none axis (frame (i+1)))):
    ∃ t≤C*W+1,
      Ticks (TM2.step (machine axis hj pairs)) t
        (cfg (some (.geom false (.run (gs a)))) none axis (frame 0))
        (cfg none none axis (frame C)):=by
  have hpref (i:ℕ) (h:i<C):∃ t ≤ i*W,
      Ticks (TM2.step (machine axis hj pairs)) t
        (cfg (some (.geom false (.run (gs a)))) none axis (frame 0))
        (cfg (some (.geom (GridJobIteration.parityAt i) (.run (gs a)))) none axis (frame i)):=by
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
  have h₃:TM2.step (machine axis hj pairs) (cfg (some (.done (GridJobIteration.parityAt C))) none axis (frame C))=
      some (cfg none none axis (frame C)):=rfl
  have hh:(C-1)*W+W=C*W:=by simpa [Nat.add_mul] using congrArg (fun n=>n*W) e
  exact ⟨t+u+1,by omega,ticks_join (ticks_join h₁ h₂) (ticks_one h₃)⟩
end SharpSparseBases.Algorithm.Binary.GridDynamicCrossLoop
