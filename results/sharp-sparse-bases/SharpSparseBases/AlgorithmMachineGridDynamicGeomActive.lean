module
public import SharpSparseBases.AlgorithmMachineGridDynamicGeomLoop
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridDynamicGeomLoop
open Turing ConditionalTM2 GridDynamicOwners
theorem run_all_active {d J P M:ℕ} {G GP:Type} [DecidableEq G] (which:G→Option (Fin M))
    (hinj:∀i j k,which i=some k→which j=some k→i=j)
    (gm:GP→TM2.Stmt (fun _ : G=>Bool) GP Reg) (gs:GP)
    (rt:Fin (J*K d)→Fin M) (hj:0<J)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign:Bool)
    (frame:ℕ→GridJobIteration.Bank d J M→List Bool) (scratch:G→List Bool) (C W:ℕ) (hC:0<C)
    (hCycle:∀ i,i<C→∃ t≤W,
      Ticks (TM2.step (machine which hinj gm gs rt hj pairs mode sign)) t
        (cfg (some (.geom (GridJobIteration.parityAt i) (.run gs))) none which (frame i) scratch)
        (cfg (some (if i+1=C then .done (GridJobIteration.parityAt (i+1)) else .geom (GridJobIteration.parityAt (i+1)) (.run gs)))
          none which (frame (i+1)) scratch)):
    ∃ t≤C*W,
      Ticks (TM2.step (machine which hinj gm gs rt hj pairs mode sign)) t
        (cfg (some (.geom false (.run gs))) none which (frame 0) scratch)
        (cfg (some (.done (GridJobIteration.parityAt C))) none which (frame C) scratch):=by
  have hpref (i:ℕ) (h:i<C):∃ t ≤ i*W,
      Ticks (TM2.step (machine which hinj gm gs rt hj pairs mode sign)) t
        (cfg (some (.geom false (.run gs))) none which (frame 0) scratch)
        (cfg (some (.geom (GridJobIteration.parityAt i) (.run gs))) none which (frame i) scratch):=by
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
end SharpSparseBases.Algorithm.Binary.GridDynamicGeomLoop
