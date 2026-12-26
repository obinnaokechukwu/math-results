module
public import SharpSparseBases.AlgorithmMachineGridJobIteration
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open Turing ConditionalTM2 StackLinker GridDynamicOwners
set_option maxHeartbeats 1000000
noncomputable def cycleMachine {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (geom:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign:Bool):Phase d J P M→Stmt d J P M
  | .job b q=>relocate (jobLayout d J M b) (.job b) (fun _=>.rearm b (rearmStart d J M)) (GridJobScoreJoin.machine rt hj geom pairs mode sign q)
  | .rearm b q=>relocate (rearmLayout d J M) (.rearm b) (fun _=>.advance b (LocalOdometer.firstPhase M)) (GridJobRearm.machine q)
  | .advance b q=>relocate (odLayout d J M) (.advance b) (fun r=>.after b (r.getD true)) (LocalOdometer.machine q)
  | .after _ overflowFlag=>.load (fun _=>some overflowFlag) .halt
  | .done _=>.halt

theorem halt_job_run {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (geom:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign parity:Bool)
    (a0 a1:GridJobScoreJoin.Bank d J M→List Bool) (high:Fin M→List Bool) (t:ℕ)
    (hc:Ticks (TM2.step (GridJobScoreJoin.machine rt hj geom pairs mode sign)) t
      ⟨some (jobStart d J P),none,a0⟩ ⟨none,none,a1⟩):
    Ticks (TM2.step (cycleMachine rt hj geom pairs mode sign)) t
      (cfg (some (.job parity (jobStart d J P))) none parity a0 high)
      (cfg (some (.rearm parity (rearmStart d J M))) none parity a1 high):=by
  have hb:Related (jobLayout d J M parity) (.job parity) (fun _=>.rearm parity (rearmStart d J M))
      (⟨some (jobStart d J P),none,a0⟩:GridJobScoreJoin.Cfg d J P M)
      (cfg (some (.job parity (jobStart d J P))) none parity a0 high):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (a0 (GridLedgerParity.paritySlot parity (GridLedgerParity.paritySlot parity k))).map id=a0 k
    rw [GridLedgerParity.parity_involutive];simp
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (jobLayout d J M parity) (.job parity) (fun _=>.rearm parity (rearmStart d J M))
    (GridJobScoreJoin.machine rt hj geom pairs mode sign) (cycleMachine rt hj geom pairs mode sign) (fun _=>rfl) hc hb
  have he:z=cfg (some (.rearm parity (rearmStart d J M))) none parity a1 high:=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (.rearm parity (rearmStart d J M)) at hp;change v=none at hv
    subst p;subst v;congr 1;funext k
    cases k with
    | inl k=>
      have hh:=congrFun hpr (GridLedgerParity.paritySlot parity k)
      change (st (.inl (GridLedgerParity.paritySlot parity (GridLedgerParity.paritySlot parity k)))).map id=a1 (GridLedgerParity.paritySlot parity k) at hh
      rw [GridLedgerParity.parity_involutive] at hh
      simpa [owners] using hh
    | inr k=>have hh:=hf (.inr k) (by intro i;change Sum.inr k ≠ Sum.inl (GridLedgerParity.paritySlot parity i);simp)
             cases k with
             | inl i=>exact hh
             | inr i=>cases i;exact hh
  exact he ▸ hz

theorem halt_rearm_run {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (geom:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign parity:Bool)
    (a:GridJobScoreJoin.Bank d J M→List Bool) (high:Fin M→List Bool) (U:ℕ)
    (hU:∀k,(a (.inl k)).length≤U):
    ∃ t≤Fintype.card (RouteBank d J M)*(U+1)+4*(a zeroBank).length+8,
      Ticks (TM2.step (cycleMachine rt hj geom pairs mode sign)) t
        (cfg (some (.rearm parity (rearmStart d J M))) none parity a high)
        (cfg (some (.advance parity (LocalOdometer.firstPhase M))) none parity (rearmOut a) high):=by
  obtain ⟨t,ht,hc⟩:=GridJobRearm.encoded (fun k=>a (.inl k)) (a zeroBank) none U hU
  have hb:Related (rearmLayout d J M) (.rearm parity) (fun _=>.advance parity (LocalOdometer.firstPhase M))
      (GridJobRearm.cfg (some (rearmStart d J M)) none (fun k=>a (.inl k)) (a zeroBank))
      (cfg (P:=P) (some (.rearm parity (rearmStart d J M))) none parity a high):=by
    refine ⟨rfl,rfl,?_⟩
    exact rearm_projection parity a high
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (rearmLayout d J M) (.rearm parity) (fun _=>.advance parity (LocalOdometer.firstPhase M))
    GridJobRearm.machine (cycleMachine rt hj geom pairs mode sign) (fun _=>rfl) hc hb
  have he:z=cfg (some (.advance parity (LocalOdometer.firstPhase M))) none parity (rearmOut a) high:=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (.advance parity (LocalOdometer.firstPhase M)) at hp;change v=none at hv
    subst p;subst v;congr 1;funext k
    have H:project (rearmLayout d J M) (owners parity (rearmOut a) high)=
      GridJobRearm.owners (GridJobRearm.initCount (GridJobRearm.cleared (fun k=>a (.inl k))) (a zeroBank)) (a zeroBank):=by
      rw [rearm_projection];rfl
    have Hk (j:GridJobRearm.Bank d J M):st (rearmSlot j)=owners parity (rearmOut a) high (rearmSlot j):=by
      have hh:=congrFun hpr j
      change project (rearmLayout d J M) st j=GridJobRearm.owners (GridJobRearm.initCount (GridJobRearm.cleared (fun k=>a (.inl k))) (a zeroBank)) (a zeroBank) j at hh
      rw [←H] at hh
      change (st (rearmSlot j)).map id=(owners parity (rearmOut a) high (rearmSlot j)).map id at hh
      simpa using hh
    cases k with
    | inl k=>cases k with
      | inl k=>exact Hk (.inl k)
      | inr k=>
        by_cases hk:(.inr k:GridJobScoreJoin.Bank d J M)=zeroBank
        · have e:(.inl (.inr k):Bank d J M)=rearmSlot (.inr (.inl ())) :=congrArg Sum.inl hk
          rw [e];exact Hk (.inr (.inl ()))
        · have hh:=hf (.inl (.inr k)) (by intro j;cases j with
              | inl j=>simp [rearmLayout,rearmSlot]
              | inr j=>cases j with
                | inl j=>cases j;exact fun e=>hk (Sum.inl.inj e)
                | inr j=>cases j;simp [rearmLayout,rearmSlot])
          cases parity <;> exact hh
    | inr k=>cases k with
      | inl i=>exact hf (.inr (.inl i)) (by intro j;cases j with
          | inl j=>simp [rearmLayout,rearmSlot]
          | inr j=>cases j <;> rename_i u <;> cases u <;> simp [rearmLayout,rearmSlot])
      | inr u=>cases u;exact Hk (.inr (.inr ()))
  exact ⟨t,ht,he ▸ hz⟩

theorem halt_advance_run {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (geom:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign parity:Bool)
    (a:GridJobScoreJoin.Bank d J M→List Bool) (low0 high0 low1 high1:Fin M→List Bool) (overflowFlag:Bool) (t:ℕ)
    (hlo:∀i,a (.inl (.inr (.inl i)))=low0 i)
    (hc:Ticks (TM2.step LocalOdometer.machine) t
      (LocalOdometer.cfg (LocalOdometer.firstPhase M) none low0 high0)
      (LocalOdometer.haltCfg overflowFlag low1 high1)):
    Ticks (TM2.step (cycleMachine rt hj geom pairs mode sign)) t
      (cfg (some (.advance parity (LocalOdometer.firstPhase M))) none parity a high0)
      (cfg (some (.after parity overflowFlag)) (some overflowFlag) parity (setLo a low1) high1):=by
  have hb:Related (odLayout d J M) (.advance parity) (fun r=>.after parity (r.getD true))
      (LocalOdometer.cfg (LocalOdometer.firstPhase M) none low0 high0)
      (cfg (P:=P) (some (.advance parity (LocalOdometer.firstPhase M))) none parity a high0):=by
    refine ⟨rfl,rfl,?_⟩
    change project (odLayout d J M) (owners parity a high0)=LocalOdometer.owners low0 high0
    rw [od_projection,show (fun i=>a (.inl (.inr (.inl i))))=low0 from funext hlo]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (odLayout d J M) (.advance parity) (fun r=>.after parity (r.getD true))
    LocalOdometer.machine (cycleMachine rt hj geom pairs mode sign) (fun _=>rfl) hc hb
  have he:z=cfg (some (.after parity overflowFlag)) (some overflowFlag) parity (setLo a low1) high1:=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (.after parity overflowFlag) at hp;change v=some overflowFlag at hv
    subst p;subst v;congr 1;funext k
    have H:project (odLayout d J M) (owners parity (setLo a low1) high1)=
      LocalOdometer.owners low1 high1:=by rw [od_projection];rfl
    have Hk (j:LocalOdometer.Bank M):st (odSlot j)=owners parity (setLo a low1) high1 (odSlot j):=by
      have hh:=congrFun hpr j
      change project (odLayout d J M) st j=LocalOdometer.owners low1 high1 j at hh
      rw [←H] at hh
      change (st (odSlot j)).map id=(owners parity (setLo a low1) high1 (odSlot j)).map id at hh
      simpa using hh
    cases k with
    | inl k=>cases k with
      | inr k=>have hh:=hf (.inl (.inr k)) (by intro j;cases j <;> simp [odLayout,odSlot])
               cases parity <;> exact hh
      | inl k=>cases k with
        | inl k=>have hh:=hf (.inl (.inl (.inl k))) (by intro j;cases j <;> simp [odLayout,odSlot])
                 cases parity <;> exact hh
        | inr k=>cases k with
          | inl i=>exact Hk (.lo i)
          | inr i=>cases i;have hh:=hf (.inl (.inl (.inr (.inr ())))) (by intro j;cases j <;> simp [odLayout,odSlot]);cases parity <;> exact hh
    | inr k=>cases k with
      | inl i=>exact Hk (.hi i)
      | inr i=>cases i;exact hf (.inr (.inr ())) (by intro j;cases j <;> simp [odLayout,odSlot])
  exact he ▸ hz


theorem halt_cycle {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (geom:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign parity:Bool)
    (a0 a1:GridJobScoreJoin.Bank d J M→List Bool) (low0 high0 low1 high1:Fin M→List Bool)
    (overflowFlag:Bool) (jobTime odTime U:ℕ)
    (hjRun:Ticks (TM2.step (GridJobScoreJoin.machine rt hj geom pairs mode sign)) jobTime
      ⟨some (jobStart d J P),none,a0⟩ ⟨none,none,a1⟩)
    (hU:∀k,(a1 (.inl k)).length≤U)
    (hlo:∀i,rearmOut a1 (.inl (.inr (.inl i)))=low0 i)
    (hod:Ticks (TM2.step LocalOdometer.machine) odTime
      (LocalOdometer.cfg (LocalOdometer.firstPhase M) none low0 high0)
      (LocalOdometer.haltCfg overflowFlag low1 high1)):
    ∃ t≤jobTime+Fintype.card (RouteBank d J M)*(U+1)+4*(a1 zeroBank).length+8+odTime+1,
      Ticks (TM2.step (cycleMachine rt hj geom pairs mode sign)) t
        (cfg (some (.job parity (jobStart d J P))) none parity a0 high0)
        (cfg none (some overflowFlag) (!parity) (toggle (setLo (rearmOut a1) low1)) high1):=by
  have h₁:=halt_job_run rt hj geom pairs mode sign parity a0 a1 high0 jobTime hjRun
  obtain ⟨t,ht,h₂⟩:=halt_rearm_run rt hj geom pairs mode sign parity a1 high0 U hU
  have h₃:=halt_advance_run rt hj geom pairs mode sign parity (rearmOut a1) low0 high0 low1 high1 overflowFlag odTime hlo hod
  have h₄:TM2.step (cycleMachine rt hj geom pairs mode sign)
    (cfg (some (.after parity overflowFlag)) (some overflowFlag) parity (setLo (rearmOut a1) low1) high1)=
      some (cfg none (some overflowFlag) (!parity) (toggle (setLo (rearmOut a1) low1)) high1):=by
    change some (⟨none,some overflowFlag,owners parity (setLo (rearmOut a1) low1) high1⟩:Cfg d J P M)=some ⟨none,some overflowFlag,owners (!parity) (toggle (setLo (rearmOut a1) low1)) high1⟩
    rw [toggle_owners]
  exact ⟨_,by omega,ticks_join (ticks_join (ticks_join h₁ h₂) h₃) (ticks_one h₄)⟩
end SharpSparseBases.Algorithm.Binary.GridJobIteration
