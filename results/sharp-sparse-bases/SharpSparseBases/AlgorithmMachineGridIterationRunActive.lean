module
public import SharpSparseBases.AlgorithmMachineGridIterationRun
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open Turing ConditionalTM2 GridDynamicOwners
theorem run_all_active {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (geom:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign:Bool)
    (frame:ℕ→GridJobScoreJoin.Bank d J M→List Bool) (high:ℕ→Fin M→List Bool) (C W:ℕ) (hC:0<C)
    (hCycle:∀ i,i<C→∃ t≤W,
      Ticks (TM2.step (machine rt hj geom pairs mode sign)) t
        (cfg (some (.job (parityAt i) (jobStart d J P))) none (parityAt i) (frame i) (high i))
        (cfg (some (if i+1=C then .done (parityAt (i+1)) else .job (parityAt (i+1)) (jobStart d J P)))
          none (parityAt (i+1)) (frame (i+1)) (high (i+1)))):
    ∃ t≤C*W,
      Ticks (TM2.step (machine rt hj geom pairs mode sign)) t
        (cfg (some (.job false (jobStart d J P))) none false (frame 0) (high 0))
        (cfg (some (.done (parityAt C))) none (parityAt C) (frame C) (high C)):=by
  have hpref (i:ℕ) (h:i<C):∃ t ≤ i*W,
      Ticks (TM2.step (machine rt hj geom pairs mode sign)) t
        (cfg (some (.job false (jobStart d J P))) none false (frame 0) (high 0))
        (cfg (some (.job (parityAt i) (jobStart d J P))) none (parityAt i) (frame i) (high i)):=by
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
  have hh:(C-1)*W+W=C*W:=by simpa [Nat.add_mul] using congrArg (fun n=>n*W) e
  exact ⟨t+u,by omega,ticks_join h₁ h₂⟩
end SharpSparseBases.Algorithm.Binary.GridJobIteration
