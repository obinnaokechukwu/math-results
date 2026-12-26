module
public import SharpSparseBases.AlgorithmMachineWeightedGroupProvisionRearm
public import SharpSparseBases.AlgorithmMachineFiniteDrainExcept
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
noncomputable section
theorem run_clear_except {d a:ℕ} (ha:0<a) (src:Source d→List Bool) (p:WeightedGroup.Phase d a)
    (s z:WeightedGroup.Bank d a→List Bool) (v r:Option Bool) (n L:ℕ)
    (h:Ticks (TM2.step (WeightedGroup.machine d a ha)) n ⟨some p,v,s⟩ ⟨none,r,z⟩)
    (hL:∀ k,k≠queue→(s k).length≤L):
    ∃ t≤n+Fintype.card (WeightedGroup.Bank d a)*(L+6*n+1)+2,
      Ticks (TM2.step (machine d a ha)) t
        ⟨some (.run p),v,owners src s⟩ ⟨none,none,owners src (parked (z queue))⟩:=by
  have hr:Related (groupLayout d a) Phase.run (fun _=>.clear (FiniteDrain.start (K d a)))
      (⟨some p,v,s⟩:WeightedGroup.Cfg d a) ⟨some (.run p),v,owners src s⟩:=⟨rfl,rfl,group_project src s⟩
  obtain ⟨u,hu,hget,hframe⟩:=halt_to_next (groupLayout d a) Phase.run
    (fun _=>.clear (FiniteDrain.start (K d a))) (WeightedGroup.machine d a ha) (machine d a ha) (fun _=>rfl) h hr
  have he:=group_frame src s z u hget hframe
  subst u
  obtain ⟨m,hm,out,hclear,hl,hv,hk⟩:=FiniteDrain.actual_clear_after_except (@keep d a)
    (WeightedGroup.machine d a ha) _ _ n L 6 h (by intro k hk;exact hL k (by simpa [keep] using hk)) (WeightedGroup.stack_calls d a ha)
  have hout:out.stk=parked (z queue):=by
    funext k
    rw [hk]
    by_cases hq:k=queue
    · subst k;simp [keep,parked]
    · simp [keep,parked,hq]
  have hoe:out=⟨none,none,parked (z queue)⟩:=by cases out;simp_all
  rw [hoe] at hclear
  have hrc:Related (groupLayout d a) (Phase.clear (a:=a)) (fun _=>.done)
      (FiniteDrain.cfg (some (FiniteDrain.start (K d a))) r z)
      ⟨some (.clear (FiniteDrain.start (K d a))),r,owners src z⟩:=⟨rfl,rfl,group_project src z⟩
  obtain ⟨w,hw,hp,hf⟩:=halt_to_next (groupLayout d a) Phase.clear (fun _=>.done)
    (FiniteDrain.machine (FiniteDrain.scratchSlots (@keep d a))) (machine d a ha) (fun _=>rfl) hclear hrc
  have hwe:=group_frame src z (parked (z queue)) w hp hf
  subst w
  have hend:TM2.step (machine d a ha) ⟨some .done,none,owners src (parked (z queue))⟩=
      some ⟨none,none,owners src (parked (z queue))⟩:=rfl
  exact ⟨n+m+1,by rw [Nat.mul_comm 6 n];omega,ticks_join (ticks_join hu hw) (ticks_one hend)⟩
end
end SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
