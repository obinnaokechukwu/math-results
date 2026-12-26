module
public import SharpSparseBases.AlgorithmMachineGridDynamicCrossLoop
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridDynamicCrossLoop
open Turing ConditionalTM2 GridDynamicOwners
theorem run_all_active {d a P:ℕ} (axis:Fin d) (hj:0<J a) (pairs:Fin P→GridPairLoop.Pair (L d (J a)))
    (frame:ℕ→GridJobIteration.Bank d (J a) (M d a)→List Bool) (C W:ℕ) (hC:0<C)
    (hCycle:∀ i,i<C→∃ t≤W,
      Ticks (TM2.step (machine axis hj pairs)) t
        (cfg (some (.geom (GridJobIteration.parityAt i) (.run (gs a)))) none axis (frame i))
        (cfg (some (if i+1=C then .done (GridJobIteration.parityAt (i+1)) else .geom (GridJobIteration.parityAt (i+1)) (.run (gs a))))
          none axis (frame (i+1)))):
    ∃ t≤C*W,
      Ticks (TM2.step (machine axis hj pairs)) t
        (cfg (some (.geom false (.run (gs a)))) none axis (frame 0))
        (cfg (some (.done (GridJobIteration.parityAt C))) none axis (frame C)):=by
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
  have hh:(C-1)*W+W=C*W:=by simpa [Nat.add_mul] using congrArg (fun n=>n*W) e
  exact ⟨t+u,by omega,ticks_join h₁ h₂⟩
end SharpSparseBases.Algorithm.Binary.GridDynamicCrossLoop
