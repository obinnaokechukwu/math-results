module
public import SharpSparseBases.AlgorithmMachineDescriptorFamilyLayout
import Mathlib.Tactic

/-! Actual shared-bank three-family scheduler. Each family's rank scratch
is distinct, but all persistent descriptor context and cumulative output
are shared as in DescriptorFamilyLayout. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorFamilies
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open DescriptorFamilyLayout
open DescriptorTupleLoad (hitMap hit_inj pairedMap paired_inj)
abbrev PairPhase:=DescriptorRankConsumer.Phase 3 (DescriptorTupleLoop.Phase 3)
abbrev PenaltyPhase:=DescriptorRankConsumer.Phase 5 PenaltyTupleLoop.Phase
abbrev HitPhase:=DescriptorRankConsumer.Phase 1 (DescriptorTupleLoop.Phase 1)
inductive Phase | pair (p:PairPhase) | penalty (p:PenaltyPhase) | hit (p:HitPhase) | done deriving DecidableEq
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def startRank (K:ℕ) (P:Type):DescriptorRankConsumer.Phase K P:=
  .rank (.init (.copy (.run (LocalRouteCopy.firstPhase K))))
noncomputable def pairMachine (sgn:Bool):PairPhase→DescriptorRankConsumer.Stmt 3 (none:DescriptorTupleLoad.Bank) (DescriptorTupleLoop.Phase 3):=
  DescriptorRankConsumer.machine none DescriptorRankStream.pairRoute .check (DescriptorTupleLoop.machine pairedMap paired_inj .paired sgn)
noncomputable def hitMachine (sgn:Bool):HitPhase→DescriptorRankConsumer.Stmt 1 (none:DescriptorTupleLoad.Bank) (DescriptorTupleLoop.Phase 1):=
  DescriptorRankConsumer.machine none DescriptorRankStream.hitRoute .check (DescriptorTupleLoop.machine hitMap hit_inj .hit sgn)
noncomputable def penaltyMachine (nz jp jnz:Bool):PenaltyPhase→DescriptorRankConsumer.Stmt 5 PenaltyTupleLoop.streamBank PenaltyTupleLoop.Phase:=
  DescriptorRankConsumer.machine PenaltyTupleLoop.streamBank DescriptorRankStream.penaltyRoute .check (PenaltyTupleLoop.machine nz jp jnz)
noncomputable def machine (nz jp jnz pairSign hitSign:Bool):Phase→Stmt
 | .pair p=>relocate pairLayout Phase.pair (fun _=>.penalty (startRank 5 _)) (pairMachine pairSign p)
 | .penalty p=>relocate penaltyLayout Phase.penalty (fun _=>.hit (startRank 1 _)) (penaltyMachine nz jp jnz p)
 | .hit p=>relocate hitLayout Phase.hit (fun _=>.done) (hitMachine hitSign p)
 | .done=>.halt
def cfg (p:Option Phase) (s:Bank→List Bool):Cfg:=⟨p,none,s⟩
def proj {K:Type} (e:Layout (fun _:K=>Bool) Alphabet) (s:Bank→List Bool):K→List Bool:=fun b=>s (e.slot b)
theorem project_eq {K:Type} (e:Layout (fun _:K=>Bool) Alphabet) (s:Bank→List Bool)
    (he:∀ b,e.symbols b=Equiv.refl Bool):project e s=proj e s:=by
  funext b;unfold project proj;rw [he];simp

theorem pair_run (nz jp jnz pairSign hitSign:Bool) (n:ℕ) (s:Bank→List Bool)
    (a z:DescriptorRankConsumer.Cfg 3 (none:DescriptorTupleLoad.Bank) (DescriptorTupleLoop.Phase 3))
    (p:PairPhase)
    (ha:a.l=some p) (hv:a.var=none) (hz:z.l=some .done) (hzv:z.var=none)
    (hview:project pairLayout s=a.stk)
    (h:Ticks (TM2.step (pairMachine pairSign)) n a z):
    ∃ t, Ticks (TM2.step (machine nz jp jnz pairSign hitSign)) (n+1)
      (cfg (some (.pair p)) s) (cfg (some (.penalty (startRank 5 _))) t) ∧
      project pairLayout t=z.stk ∧
      ∀ q,(∀ r,q≠pairSlot r)→t q=s q:=by
  have hz':z=⟨some .done,none,z.stk⟩:=by cases z;simp_all
  have hh:TM2.step (pairMachine pairSign) z=some ⟨none,none,z.stk⟩:=by rw [hz'];rfl
  have hr:Related pairLayout Phase.pair (fun _=>.penalty (startRank 5 _)) a (cfg (some (.pair p)) s):=by
    exact ⟨by simp [cfg,Label,ha],by simp [cfg,hv],hview⟩
  exact halt_to_next pairLayout Phase.pair (fun _=>.penalty (startRank 5 _))
    (pairMachine pairSign) (machine nz jp jnz pairSign hitSign) (fun _=>rfl) (ticks_join h (ticks_one hh)) hr

theorem penalty_run (nz jp jnz pairSign hitSign:Bool) (n:ℕ) (s:Bank→List Bool)
    (a z:DescriptorRankConsumer.Cfg 5 PenaltyTupleLoop.streamBank PenaltyTupleLoop.Phase)
    (p:PenaltyPhase)
    (ha:a.l=some p) (hv:a.var=none) (hz:z.l=some .done) (hzv:z.var=none)
    (hview:project penaltyLayout s=a.stk)
    (h:Ticks (TM2.step (penaltyMachine nz jp jnz)) n a z):
    ∃ t, Ticks (TM2.step (machine nz jp jnz pairSign hitSign)) (n+1)
      (cfg (some (.penalty p)) s) (cfg (some (.hit (startRank 1 _))) t) ∧
      project penaltyLayout t=z.stk ∧
      ∀ q,(∀ r,q≠penaltySlot r)→t q=s q:=by
  have hz':z=⟨some .done,none,z.stk⟩:=by cases z;simp_all
  have hh:TM2.step (penaltyMachine nz jp jnz) z=some ⟨none,none,z.stk⟩:=by rw [hz'];rfl
  have hr:Related penaltyLayout Phase.penalty (fun _=>.hit (startRank 1 _)) a (cfg (some (.penalty p)) s):=by
    exact ⟨by simp [cfg,Label,ha],by simp [cfg,hv],hview⟩
  exact halt_to_next penaltyLayout Phase.penalty (fun _=>.hit (startRank 1 _))
    (penaltyMachine nz jp jnz) (machine nz jp jnz pairSign hitSign) (fun _=>rfl) (ticks_join h (ticks_one hh)) hr

theorem hit_run (nz jp jnz pairSign hitSign:Bool) (n:ℕ) (s:Bank→List Bool)
    (a z:DescriptorRankConsumer.Cfg 1 (none:DescriptorTupleLoad.Bank) (DescriptorTupleLoop.Phase 1))
    (p:HitPhase)
    (ha:a.l=some p) (hv:a.var=none) (hz:z.l=some .done) (hzv:z.var=none)
    (hview:project hitLayout s=a.stk)
    (h:Ticks (TM2.step (hitMachine hitSign)) n a z):
    ∃ t, Ticks (TM2.step (machine nz jp jnz pairSign hitSign)) (n+1)
      (cfg (some (.hit p)) s) (cfg (some (.done)) t) ∧
      project hitLayout t=z.stk ∧
      ∀ q,(∀ r,q≠hitSlot r)→t q=s q:=by
  have hz':z=⟨some .done,none,z.stk⟩:=by cases z;simp_all
  have hh:TM2.step (hitMachine hitSign) z=some ⟨none,none,z.stk⟩:=by rw [hz'];rfl
  have hr:Related hitLayout Phase.hit (fun _=>.done) a (cfg (some (.hit p)) s):=by
    exact ⟨by simp [cfg,Label,ha],by simp [cfg,hv],hview⟩
  exact halt_to_next hitLayout Phase.hit (fun _=>.done)
    (hitMachine hitSign) (machine nz jp jnz pairSign hitSign) (fun _=>rfl) (ticks_join h (ticks_one hh)) hr
end SharpSparseBases.Algorithm.Binary.DescriptorFamilies
