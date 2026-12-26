module
public import SharpSparseBases.AlgorithmMachineSampleOuterAlias
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleOuterLoop
open Turing StackLinker CountedStackCompiler ConditionalTM2
inductive LiftGroupPhase (d:ℕ) | run (p:SampleGroupAttempt.Phase d) | done
abbrev LiftCfg d:=TM2.Cfg (Alphabet d (GBank d)) (LiftGroupPhase d) Reg
noncomputable def liftedGroup (d:ℕ):Child d (GBank d) (LiftGroupPhase d)
 | .run p=>relocate (groupLayout d) LiftGroupPhase.run (fun _=>.done) (SampleGroupAttempt.machine d p)
 | .done=>.halt
theorem lifted_group_run {d:ℕ} (base:Bank d (GBank d)→List Bool) (tail old new:List Bool) (v:ℕ) (b:Fin d→ℕ)
    (hBlank:∀k:GBank d,SampleGroupAttempt.keep k=false→base (.group k)=[])
    (n:ℕ) (hRun:Ticks (TM2.step (SampleGroupAttempt.machine d)) n
       (SampleGroupAttempt.input (groupSource base v b) old)
       ⟨none,none,SampleGroupAttempt.owners (groupSource base v b) new⟩):
    Ticks (TM2.step (liftedGroup d)) (n+1)
      (⟨some (.run (SampleGroupAttempt.start d)),none,decoded base tail .queue old v b⟩:LiftCfg d)
      ⟨none,none,decoded base tail .queue new v b⟩:=by
  obtain ⟨z,hZ,hP,hF⟩:=halt_to_next (groupLayout d) LiftGroupPhase.run (fun _=>.done)
    (SampleGroupAttempt.machine d) (liftedGroup d) (fun _=>rfl) hRun
    (b:=⟨some (.run (SampleGroupAttempt.start d)),none,decoded base tail .queue old v b⟩)
    ⟨rfl,rfl,projected_group base tail old v b hBlank⟩
  have hz:z=decoded base tail .queue new v b:=by
    funext k
    by_cases hk:∃j:GBank d,k=groupSlot j
    · obtain ⟨j,rfl⟩:=hk
      have H:=congrFun hP j
      change List.map id _=_ at H
      rw [List.map_id] at H
      have E:=congrFun (projected_group base tail new v b hBlank) j
      change List.map id _=_ at E
      rw [List.map_id] at E
      exact H.trans E.symm
    · rw [hF k (by intro j e;exact hk ⟨j,e⟩)]
      cases k with
      | params _=>rfl
      | decode _=>rfl
      | group j=>
        have hj:j≠SampleGroupAttempt.Bank.queue:=by intro e;subst j;exact hk ⟨.queue,rfl⟩
        simp [decoded,state,hj]
  rw [hz] at hZ
  exact ticks_join hZ (ticks_one rfl)
theorem lifted_group_rearm {d:ℕ} (base:Bank d (GBank d)→List Bool) (tail old new:List Bool) (v:ℕ) (b:Fin d→ℕ)
    (hBlank:∀k:GBank d,SampleGroupAttempt.keep k=false→base (.group k)=[])
    (L n:ℕ) (hV:v≤L) (hb:∀i,b i≤L)
    (hRun:Ticks (TM2.step (SampleGroupAttempt.machine d)) n
       (SampleGroupAttempt.input (groupSource base v b) old)
       ⟨none,none,SampleGroupAttempt.owners (groupSource base v b) new⟩):
    ∃t≤n+DecoderScratch d*(L+1)+3,Ticks (TM2.step (rearmMachine (liftedGroup d))) t
      ⟨some (.run (.run (SampleGroupAttempt.start d))),none,decoded base tail .queue old v b⟩
      ⟨none,none,state base tail .queue new⟩:=by
  obtain ⟨t,ht,H⟩:=decoder_rearm (liftedGroup d) (.run (SampleGroupAttempt.start d)) base .queue tail old new v b L (n+1)
     hV hb (lifted_group_run base tail old new v b hBlank n hRun)
  exact ⟨t,by omega,H⟩
end SharpSparseBases.Algorithm.Binary.SampleOuterLoop
