module
public import SharpSparseBases.AlgorithmMachineGridJobScoreSource
public import SharpSparseBases.AlgorithmMachineFiniteDrainInventory
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobRearm
open Turing ConditionalTM2 StackLinker GridDynamicOwners
set_option maxHeartbeats 2000000

abbrev Bank (d J M:ℕ):=RouteBank d J M⊕(Unit⊕Unit)
abbrev Alphabet {d J M:ℕ} (_:Bank d J M):=Bool
abbrev Reg:=Option Bool
instance decEq (d J M:ℕ):DecidableEq (Bank d J M):=by
  letI : DecidableEq (RouteBank d J M):=GridRankRouteJoin.routeDecEq d J M
  change DecidableEq (RouteBank d J M⊕(Unit⊕Unit))
  infer_instance
instance routeFintype (d J M:ℕ):Fintype (RouteBank d J M):=by
  letI:Fintype (GridDynamicOwners.Bank d J):=inferInstance
  change Fintype (GridDynamicOwners.Bank d J⊕(Fin M⊕Unit))
  infer_instance

def keepJob {d J:ℕ}:GridDynamicOwners.Bank d J→Bool
  | .inr (.axis _)=>true
  | .inl (.inl (.inl (.inl (.inr (.radix _)))))=>true
  | .inl (.inl (.inl (.inl (.inr .data))))=>true
  | _=>false
def keep {d J M:ℕ}:RouteBank d J M→Bool
  | .inl k=>keepJob k
  | .inr (.inl _)=>true
  | .inr (.inr ())=>false

noncomputable def inventory (d J M:ℕ):Fin (Fintype.card (FiniteDrain.Scratch (keep (d:=d) (J:=J) (M:=M))))→RouteBank d J M:=
  FiniteDrain.scratchSlots keep
inductive PhaseN (D:ℕ)
  | clear (q:FiniteDrain.Phase D)
  | copy (side:Bool) (q:CompactCopy.Phase)
  | done
abbrev Phase (d J M:ℕ):=PhaseN (Fintype.card (FiniteDrain.Scratch (keep (d:=d) (J:=J) (M:=M))))
noncomputable def drainLayout (d J M:ℕ):Layout (FiniteDrain.Alphabet (B:=RouteBank d J M)) (Alphabet (d:=d) (J:=J) (M:=M)):=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def copySlot {d J M:ℕ} (side:Bool):CompactCopy.Bank→Bank d J M
  | .source=>.inr (.inl ())
  | .out=>.inl (GridJobScoreJoin.countBank side)
  | .work=>.inr (.inr ())
def copyLayout (d J M:ℕ) (side:Bool):Layout CompactCopy.Alphabet (Alphabet (d:=d) (J:=J) (M:=M)):=
  ⟨⟨copySlot side,by intro i j h;cases i <;> cases j <;> simp_all [copySlot]⟩,fun _=>Equiv.refl Bool⟩
abbrev Cfg (d J M:ℕ):=TM2.Cfg (Alphabet (d:=d) (J:=J) (M:=M)) (Phase d J M) Reg
abbrev Stmt (d J M:ℕ):=TM2.Stmt (Alphabet (d:=d) (J:=J) (M:=M)) (Phase d J M) Reg
noncomputable def machine {d J M:ℕ}:Phase d J M→Stmt d J M
  | .clear q=>relocate (drainLayout d J M) .clear (fun _=>.copy false .take) (FiniteDrain.machine (inventory d J M) q)
  | .copy b q=>relocate (copyLayout d J M b) (.copy b) (fun _=>if b then .done else .copy true .take) (CompactCopy.machine q)
  | .done=>.halt
def owners {d J M:ℕ} (s:RouteBank d J M→List Bool) (zero:List Bool):Bank d J M→List Bool
  | .inl k=>s k
  | .inr (.inl ())=>zero
  | .inr (.inr ())=>[]
def cfg {d J M:ℕ} (p:Option (Phase d J M)) (r:Reg) (s:RouteBank d J M→List Bool) (zero:List Bool):Cfg d J M:=⟨p,r,owners s zero⟩
def cleared {d J M:ℕ} (s:RouteBank d J M→List Bool):RouteBank d J M→List Bool:=fun k=>if keep k then s k else []
def initCount {d J M:ℕ} (s:RouteBank d J M→List Bool) (z:List Bool):RouteBank d J M→List Bool:=
  Function.update (Function.update s (GridJobScoreJoin.countBank false) z) (GridJobScoreJoin.countBank true) z

theorem clear_run {d J M:ℕ} (s:RouteBank d J M→List Bool) (zero:List Bool) (r:Reg) (U:ℕ)
    (hU:∀k,(s k).length≤U):
    ∃ t≤Fintype.card (RouteBank d J M)*(U+1)+1,
      Ticks (TM2.step machine) t
        (cfg (some (.clear (FiniteDrain.start (Fintype.card (FiniteDrain.Scratch (keep (d:=d) (J:=J) (M:=M))))))) r s zero)
        (cfg (some (.copy false .take)) none (cleared s) zero):=by
  obtain ⟨t,ht,z,hc,hl,hv,hs⟩:=FiniteDrain.actual_clear keep s r U hU
  have he:z=FiniteDrain.cfg none none (cleared s):=by
    rcases z with ⟨p,v,st⟩
    change p=none at hl;change v=none at hv
    subst p;subst v;congr 1;funext k;exact hs k
  rw [he] at hc
  have hb:Related (drainLayout d J M) PhaseN.clear (fun _=>.copy false .take)
      (FiniteDrain.cfg (some (FiniteDrain.start (Fintype.card (FiniteDrain.Scratch (keep (d:=d) (J:=J) (M:=M)))))) r s)
      (cfg (some (.clear (FiniteDrain.start (Fintype.card (FiniteDrain.Scratch (keep (d:=d) (J:=J) (M:=M))))))) r s zero):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (s k).map id=s k;simp
  obtain ⟨c,hc',hr,hf⟩:=relocate_run (drainLayout d J M) PhaseN.clear (fun _=>.copy false .take)
    (FiniteDrain.machine (inventory d J M)) machine (fun _=>rfl) hc hb
  have he':c=cfg (some (.copy false .take)) none (cleared s) zero:=by
    rcases c with ⟨p,v,st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (.copy false .take) at hp;change v=none at hv
    subst p;subst v;congr 1;funext k
    cases k with
    | inl k=>have hh:=congrFun hpr k;change (st (.inl k)).map id=cleared s k at hh;simpa [owners] using hh
    | inr k=>have h:=hf (.inr k) (by intro i;simp [drainLayout]);cases k with
      | inl k=>cases k;exact h
      | inr k=>cases k;exact h
  exact ⟨t,ht,he' ▸ hc'⟩


theorem copy_run {d J M:ℕ} (side:Bool) (s:RouteBank d J M→List Bool) (zero:List Bool) (r:Reg)
    (h:s (GridJobScoreJoin.countBank side)=[]):
    Ticks (TM2.step machine) (2*zero.length+3)
      (cfg (some (.copy side .take)) r s zero)
      (cfg (some (if side then .done else .copy true .take)) none
        (Function.update s (GridJobScoreJoin.countBank side) zero) zero):=by
  have hc:=CompactCopy.encoded_copy zero [] r
  simp only [List.append_nil] at hc
  have hb:Related (copyLayout d J M side) (.copy side) (fun _=>if side then .done else .copy true .take)
      (CompactCopy.cfg .take r zero [] []) (cfg (some (.copy side .take)) r s zero):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    cases k <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,h]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (copyLayout d J M side) (.copy side) (fun _=>if side then .done else .copy true .take)
    CompactCopy.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (if side then .done else .copy true .take)) none
      (Function.update s (GridJobScoreJoin.countBank side) zero) zero:=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (if side then .done else .copy true .take) at hp;change v=none at hv
    subst p;subst v;congr 1;funext k
    have H (j:CompactCopy.Bank):st (copySlot side j)=CompactCopy.owners zero [] zero j:=by
      have hh:=congrFun hpr j;simp [project,copyLayout] at hh;exact hh
    cases k with
    | inl k=>
      by_cases hk:k=GridJobScoreJoin.countBank side
      · subst k;simpa [copySlot,owners,CompactCopy.owners] using H .out
      · have hh:=hf (.inl k) (by intro j;cases j <;> simp [copyLayout,copySlot,hk])
        simpa [cfg,owners,Function.update_of_ne hk] using hh
    | inr k=>cases k with
      | inl k=>cases k;exact H .source
      | inr k=>cases k;exact H .work
  exact he ▸ hz

theorem encoded {d J M:ℕ} (s:RouteBank d J M→List Bool) (zero:List Bool) (r:Reg) (U:ℕ)
    (hU:∀k,(s k).length≤U):
    ∃ t≤Fintype.card (RouteBank d J M)*(U+1)+4*zero.length+8,
      Ticks (TM2.step machine) t
        (cfg (some (.clear (FiniteDrain.start (Fintype.card (FiniteDrain.Scratch (keep (d:=d) (J:=J) (M:=M))))))) r s zero)
        (cfg none none (initCount (cleared s) zero) zero):=by
  obtain ⟨t,ht,h₁⟩:=clear_run s zero r U hU
  have hzero:∀b,(cleared s) (GridJobScoreJoin.countBank b)=[]:=by intro b;cases b <;> rfl
  have h₂:=copy_run false (cleared s) zero none (hzero false)
  let s':=Function.update (cleared s) (GridJobScoreJoin.countBank false) zero
  have htrue:s' (GridJobScoreJoin.countBank true)=[]:=by rw [show s' (GridJobScoreJoin.countBank true)=(cleared s) (GridJobScoreJoin.countBank true) from rfl];exact hzero true
  have h₃:=copy_run true s' zero none htrue
  have h₄:TM2.step machine (cfg (some .done) none (initCount (cleared s) zero) zero)=
    some (cfg none none (initCount (cleared s) zero) zero):=rfl
  exact ⟨_,by omega,ticks_join (ticks_join (ticks_join h₁ h₂) h₃) (ticks_one h₄)⟩
end SharpSparseBases.Algorithm.Binary.GridJobRearm
