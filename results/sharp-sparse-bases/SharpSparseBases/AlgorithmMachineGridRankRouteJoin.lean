module
public import SharpSparseBases.AlgorithmMachineGridRankRouteOwners
public import SharpSparseBases.AlgorithmMachineGridJobRoutingCopy
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRankRouteJoin
open Turing ConditionalTM2 StackLinker GridJobs GridDynamicOwners
set_option synthInstance.maxSize 128
instance routeDecEq (d J M:ℕ):DecidableEq (RouteBank d J M):=by
  letI : DecidableEq (Bank d J) := inferInstance
  letI : DecidableEq (Fin M ⊕ Unit) := inferInstance
  change DecidableEq (Bank d J ⊕ (Fin M ⊕ Unit))
  infer_instance

inductive Phase (d J P:ℕ)
  | route (q:LocalRouteCopy.Phase (J*K d))
  | job (q:GridDynamicJob.Phase d J P)
  | done
abbrev Reg:=Option Bool
abbrev Cfg (d J P M:ℕ):=TM2.Cfg (RouteAlphabet (d:=d) (J:=J) (M:=M)) (Phase d J P) Reg
abbrev Stmt (d J P M:ℕ):=TM2.Stmt (RouteAlphabet (d:=d) (J:=J) (M:=M)) (Phase d J P) Reg
def jobLayout (d J M:ℕ):Layout (Alphabet (d:=d) (J:=J)) (RouteAlphabet (d:=d) (J:=J) (M:=M)):=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def startJob (d J P:ℕ):GridDynamicJob.Phase d J P:=.init (GridSupportInitLoop.start (fun _=>false))
def machine {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)):Phase d J P→Stmt d J P M
  | .route q=>relocate (routeLayout d J M) .route (fun _=>.job (startJob d J P)) (LocalRouteCopy.machine rt q)
  | .job q=>relocate (jobLayout d J M) .job (fun _=>.done) (GridDynamicJob.machine hj flag pairs q)
  | .done=>.halt

def owners {d J M:ℕ} (oc:Bank d J→List Bool) (src:Fin M→ℕ):RouteBank d J M→List Bool
  | .inl k=>oc k
  | .inr (.inl i)=>tok (src i)
  | .inr (.inr ())=>[]
def cfg {d J P M:ℕ} (p:Option (Phase d J P)) (r:Reg) (oc:Bank d J→List Bool) (src:Fin M→ℕ):Cfg d J P M:=
  ⟨p,r,owners oc src⟩

theorem route_projection {d J M:ℕ} (slots fixed high:Fin (L d J)→ℕ) (rl:Fin (J*2)→ℕ)
    (rad:Fin (K d)→ℕ) (data:List Bool) (w:ℕ) (support:Fin d→List ℕ) (flags:List Bool)
    (src:Fin M→ℕ):
    project (routeLayout d J M) (owners (combined slots fixed high rl rad data w support flags) src)=
      LocalRouteCopy.owners (fun i=>tok (src i)) (fun i=>tok (keyValue slots rl (destKey d J i))) :=by
  funext k
  cases k with
  | source i=>simp [project,routeLayout,routeSlot,owners,LocalRouteCopy.owners]
  | work=>simp [project,routeLayout,routeSlot,owners,LocalRouteCopy.owners]
  | dest i=>simp [project,routeLayout,routeSlot,owners,LocalRouteCopy.owners,destSlot,Function.comp_apply,combined_key]

theorem route_run {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (slots:Fin (L d J)→ℕ) (rl:Fin (J*2)→ℕ)
    (rad:Fin (K d)→ℕ) (data:List Bool) (w:ℕ) (support:Fin d→List ℕ)
    (src:Fin M→ℕ) (v:Reg) (U:ℕ) (hs:∀i,src i≤U)
    (hv:∀i,keyValue slots rl (destKey d J i)=src (rt i)):
    ∃ t≤J*K d*(2*U+4)+1,
      Ticks (TM2.step (machine rt hj flag pairs)) t
        (cfg (some (.route (LocalRouteCopy.firstPhase (J*K d)))) v
          (combined (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0) rad data w support []) src)
        (cfg (some (.job (startJob d J P))) none
          (combined slots (fun _=>0) (fun _=>0) rl rad data w support []) src):=by
  have hpos:0<J*K d:=Nat.mul_pos hj (by unfold K;omega)
  obtain ⟨t,ht,hc⟩:=routed_rank_bound rt src hpos v U hs
  let o0:=combined (d:=d) (J:=J) (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0) rad data w support []
  let o1:=combined slots (fun _=>0) (fun _=>0) rl rad data w support []
  have hb:Related (routeLayout d J M) (Phase.route (P:=P)) (fun _=>.job (startJob d J P))
      (LocalRouteCopy.cfg (some (LocalRouteCopy.firstPhase (J*K d))) v (fun i=>tok (src i)) (fun _=>[]))
      (cfg (P:=P) (some (.route (LocalRouteCopy.firstPhase (J*K d)))) v o0 src):=by
    refine ⟨rfl,rfl,?_⟩
    change project (routeLayout d J M) (owners o0 src)=_
    rw [show o0=combined (d:=d) (J:=J) (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0) rad data w support [] from rfl,route_projection]
    congr 1
    funext i;cases destKey d J i <;> rfl
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (routeLayout d J M) (Phase.route (P:=P)) (fun _=>.job (startJob d J P))
    (LocalRouteCopy.machine rt) (machine rt hj flag pairs) (fun _=>rfl) hc hb
  have he:z=cfg (some (.job (startJob d J P))) none o1 src:=by
    rcases z with ⟨p,v',st⟩
    obtain ⟨hp,hv',hpr⟩:=hr
    change p=some (.job (startJob d J P)) at hp
    change v'=none at hv'
    subst p;subst v'
    congr 1;funext k
    have H:project (routeLayout d J M) (owners o1 src)=
        LocalRouteCopy.owners (fun i=>tok (src i)) (fun i=>tok (src (rt i))):=by
      unfold o1
      rw [route_projection]
      congr 1;funext i;rw [hv]
    have Hk (k:LocalRouteCopy.Bank M (J*K d)):st (routeSlot k)=owners o1 src (routeSlot k):=by
      have h₁:=congrFun hpr k
      change project (routeLayout d J M) st k=LocalRouteCopy.owners (fun i=>tok (src i)) (fun i=>tok (src (rt i))) k at h₁
      rw [←H] at h₁
      simpa [project,routeLayout,LocalRouteCopy.cfg] using h₁
    cases k with
    | inr k=>cases k with
      | inl i=>exact Hk (.source i)
      | inr i=>cases i;exact Hk .work
    | inl k=>
      by_cases hk:∃i,k=destSlot d J i
      · obtain ⟨i,rfl⟩:=hk;exact Hk (.dest i)
      · have hne:∀i, k≠destSlot d J i:=fun i h=>hk ⟨i,h⟩
        have hf':st (.inl k)=o0 k:=hf (.inl k) (by intro i;cases i <;> simp_all [routeLayout,routeSlot])
        change st (.inl k)=o1 k
        rw [hf']
        exact route_outside _ _ _ _ _ _ _ _ _ _ _ k hne
  exact ⟨t,ht,he ▸ hz⟩

theorem job_run {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (o0 o1:Bank d J→List Bool) (src:Fin M→ℕ) (t:ℕ)
    (hh:Ticks (TM2.step (GridDynamicJob.machine hj flag pairs)) t
      (GridDynamicJob.cfg (some (startJob d J P)) none o0) (GridDynamicJob.cfg none none o1)):
    Ticks (TM2.step (machine rt hj flag pairs)) t
      (cfg (some (.job (startJob d J P))) none o0 src)
      (cfg (some .done) none o1 src):=by
  have hb:Related (jobLayout d J M) Phase.job (fun _=>Phase.done)
      (GridDynamicJob.cfg (some (startJob d J P)) none o0)
      (cfg (some (.job (startJob d J P))) none o0 src):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (o0 k).map id=o0 k
    simp
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (jobLayout d J M) Phase.job (fun _=>Phase.done)
    (GridDynamicJob.machine hj flag pairs) (machine rt hj flag pairs) (fun _=>rfl) hh hb
  have he:z=cfg (some .done) none o1 src:=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some .done at hp;change v=none at hv
    subst p;subst v;congr 1;funext k
    cases k with
    | inl k=>have h:=congrFun hpr k;change (st (.inl k)).map id=o1 k at h;change st (.inl k)=o1 k;simpa using h
    | inr k=>have h:=hf (.inr k) (by intro i;simp [jobLayout]);cases k with
      | inl i=>exact h
      | inr i=>cases i;exact h
  exact he ▸ hz

end SharpSparseBases.Algorithm.Binary.GridRankRouteJoin
