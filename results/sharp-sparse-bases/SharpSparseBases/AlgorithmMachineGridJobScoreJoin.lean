module
public import SharpSparseBases.AlgorithmMachineGridRankRouteSource
public import SharpSparseBases.AlgorithmMachineGridScaleOnlineSource
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobScoreJoin
open Turing ConditionalTM2 StackLinker GridDynamicOwners
abbrev Bank (d J M:ℕ):=RouteBank d J M⊕GridScaleOnlineJoin.Bank
abbrev Alphabet {d J M:ℕ} (_:Bank d J M):=Bool
abbrev Reg:=Option Bool
instance bankDecEq (d J M:ℕ):DecidableEq (Bank d J M):=by
  letI : DecidableEq (RouteBank d J M):=GridRankRouteJoin.routeDecEq d J M
  letI : DecidableEq GridScaleOnlineJoin.Bank:=inferInstance
  change DecidableEq (RouteBank d J M⊕GridScaleOnlineJoin.Bank)
  infer_instance
inductive Phase (d J P:ℕ)
  | job (q:GridRankRouteJoin.Phase d J P)
  | score (q:GridScaleOnlineJoin.Phase)
  | done
abbrev Cfg (d J P M:ℕ):=TM2.Cfg (Alphabet (d:=d) (J:=J) (M:=M)) (Phase d J P) Reg
abbrev Stmt (d J P M:ℕ):=TM2.Stmt (Alphabet (d:=d) (J:=J) (M:=M)) (Phase d J P) Reg
def jobLayout (d J M:ℕ):Layout (RouteAlphabet (d:=d) (J:=J) (M:=M)) (Alphabet (d:=d) (J:=J) (M:=M)):=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def countBank {d J M:ℕ} (b:Bool):RouteBank d J M:=.inl (.inl (.inr (.word b)))
def numBank:GridScaleOnlineJoin.Bank:=.inl (.inl .num)
def denBank:GridScaleOnlineJoin.Bank:=.inl (.inl .den)
def scoreSlot {d J M:ℕ} (j:GridScaleOnlineJoin.Bank):Bank d J M:=
  if j=numBank then .inl (countBank false)
  else if j=denBank then .inl (countBank true)
  else .inr j
def scoreLayout (d J M:ℕ):Layout GridScaleOnlineJoin.Alphabet (Alphabet (d:=d) (J:=J) (M:=M)):=
  ⟨⟨scoreSlot,by
    intro i j h
    by_cases hi:i=numBank <;> by_cases hj:j=numBank <;>
      by_cases di:i=denBank <;> by_cases dj:j=denBank <;> simp_all [scoreSlot,numBank,denBank,countBank]⟩,
    fun _=>Equiv.refl Bool⟩
def startScore:GridScaleOnlineJoin.Phase:=.scale (.copy false .take)
def machine {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (geom:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign:Bool):Phase d J P→Stmt d J P M
  | .job q=>relocate (jobLayout d J M) .job (fun _=>.score startScore) (GridRankRouteJoin.machine rt hj geom pairs q)
  | .score q=>relocate (scoreLayout d J M) .score (fun _=>.done) (GridScaleOnlineJoin.machine mode sign q)
  | .done=>.halt

def separate {d J M:ℕ} (a:RouteBank d J M→List Bool) (b:GridScaleOnlineJoin.Bank→List Bool):Bank d J M→List Bool
  | .inl k=>a k
  | .inr k=>if k=numBank ∨ k=denBank then [] else b k
def cfg {d J P M:ℕ} (p:Option (Phase d J P)) (r:Reg)
    (a:RouteBank d J M→List Bool) (b:GridScaleOnlineJoin.Bank→List Bool):Cfg d J P M:=⟨p,r,separate a b⟩

theorem job_run {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (geom:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (m:GridAtomScale.Mode) (sign:Bool)
    (a0 a1:RouteBank d J M→List Bool) (b:GridScaleOnlineJoin.Bank→List Bool)
    (p:GridRankRouteJoin.Phase d J P) (r:Reg) (t:ℕ)
    (hh:Ticks (TM2.step (GridRankRouteJoin.machine rt hj geom pairs)) t
      ⟨some p,r,a0⟩ ⟨none,none,a1⟩):
    Ticks (TM2.step (machine rt hj geom pairs m sign)) t
      (cfg (some (.job p)) r a0 b) (cfg (some (.score startScore)) none a1 b):=by
  have hb:Related (jobLayout d J M) Phase.job (fun _=>.score startScore)
      (⟨some p,r,a0⟩:GridRankRouteJoin.Cfg d J P M) (cfg (some (.job p)) r a0 b):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (a0 k).map id=a0 k
    simp
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (jobLayout d J M) Phase.job (fun _=>.score startScore)
    (GridRankRouteJoin.machine rt hj geom pairs) (machine rt hj geom pairs m sign) (fun _=>rfl) hh hb
  have he:z=cfg (some (.score startScore)) none a1 b:=by
    rcases z with ⟨p',r',st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p'=some (.score startScore) at hp;change r'=none at hv
    subst p';subst r';congr 1;funext k
    cases k with
    | inl k=>have h:=congrFun hpr k
             change (st (.inl k)).map id=a1 k at h
             simpa [separate] using h
    | inr k=>exact hf (.inr k) (by intro i;simp [jobLayout])
  exact he ▸ hz

def retireCount {d J M:ℕ} (a:RouteBank d J M→List Bool):RouteBank d J M→List Bool:=
  Function.update (Function.update a (countBank false) []) (countBank true) []

theorem score_projection {d J M:ℕ} (a:RouteBank d J M→List Bool) (b:GridScaleOnlineJoin.Bank→List Bool)
    (hn:a (countBank false)=b numBank) (hd:a (countBank true)=b denBank):
    project (scoreLayout d J M) (separate a b)=b:=by
  funext k
  by_cases h:k=numBank
  · subst k;simp [project,scoreLayout,scoreSlot,separate,hn]
  · by_cases h':k=denBank
    · subst k;simp [project,scoreLayout,scoreSlot,separate,hd,numBank,denBank]
    · simp [project,scoreLayout,scoreSlot,separate,h,h']


theorem count_retired {d J M:ℕ} (a:RouteBank d J M→List Bool) (b:Bool):
    retireCount a (countBank b)=[]:=by
  cases b <;> simp [retireCount,countBank]

theorem score_run {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (geom:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (m:GridAtomScale.Mode) (sign:Bool)
    (a:RouteBank d J M→List Bool) (b0 b1:GridScaleOnlineJoin.Bank→List Bool)
    (r:Reg) (t:ℕ)
    (hn:a (countBank false)=b0 numBank) (hd:a (countBank true)=b0 denBank)
    (hn':b1 numBank=[]) (hd':b1 denBank=[])
    (hh:Ticks (TM2.step (GridScaleOnlineJoin.machine m sign)) t
      ⟨some startScore,r,b0⟩ ⟨none,none,b1⟩):
    Ticks (TM2.step (machine rt hj geom pairs m sign)) t
      (cfg (some (.score startScore)) r a b0)
      (cfg (some .done) none (retireCount a) b1):=by
  have hb:Related (scoreLayout d J M) (Phase.score (P:=P)) (fun _=>.done)
      (⟨some startScore,r,b0⟩:GridScaleOnlineJoin.Cfg) (cfg (some (.score startScore)) r a b0):=by
    refine ⟨rfl,rfl,?_⟩
    exact score_projection a b0 hn hd
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (scoreLayout d J M) Phase.score (fun _=>.done)
    (GridScaleOnlineJoin.machine m sign) (machine rt hj geom pairs m sign) (fun _=>rfl) hh hb
  have he:z=cfg (some .done) none (retireCount a) b1:=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some .done at hp;change v=none at hv
    subst p;subst v;congr 1;funext k
    have H:project (scoreLayout d J M) (separate (retireCount a) b1)=b1:=
      score_projection (retireCount a) b1 ((count_retired a false).trans hn'.symm) ((count_retired a true).trans hd'.symm)
    have Hk (j:GridScaleOnlineJoin.Bank):st (scoreSlot j)=separate (retireCount a) b1 (scoreSlot j):=by
      have hh:=congrFun hpr j
      change project (scoreLayout d J M) st j=b1 j at hh
      rw [←H] at hh
      change (st (scoreSlot j)).map id=(separate (retireCount a) b1 (scoreSlot j)).map id at hh
      simpa using hh
    classical
    by_cases hk:∃j,k=scoreSlot j
    · obtain ⟨j,rfl⟩:=hk;exact Hk j
    · have hne:∀j,k≠scoreSlot j:=fun j h=>hk ⟨j,h⟩
      have ho:=hf k hne
      cases k with
      | inl k=>
        have h0:k≠countBank false:=fun h=>hne numBank (by simp [scoreSlot,h])
        have h1:k≠countBank true:=fun h=>hne denBank (by simp [scoreSlot,numBank,denBank,h])
        simpa [cfg,separate,retireCount,Function.update_of_ne h0,Function.update_of_ne h1] using ho
      | inr k=>
        by_cases h:k=numBank ∨ k=denBank
        · simpa [cfg,separate,h] using ho
        · have h':k≠numBank:=fun hh=>h (Or.inl hh)
          have h'':k≠denBank:=fun hh=>h (Or.inr hh)
          exact False.elim (hne k (by simp [scoreSlot,h',h'']))
  exact he ▸ hz
end SharpSparseBases.Algorithm.Binary.GridJobScoreJoin
