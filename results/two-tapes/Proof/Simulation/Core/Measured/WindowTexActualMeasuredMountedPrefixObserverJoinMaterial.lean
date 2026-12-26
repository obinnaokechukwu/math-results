module
public import WindowTexActualLateProjectedRunJoinMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact observed physical field on the actual joined prefix.
The native mounted local trace retags only control and is linked to
the original prefix at the same paid clock. The observer is a
separately owned physical cell read (not a guessed controller state).
Applying this once per actual original field avoids normalizing a
whole selected machine and Work proposition together. -/
theorem texActualMeasuredMountedPrefixObserverJoinMaterial
    {Q q a b:Nat}{alpha:Type}
    (S:Table Q a b) (localBank:Table q a b)
    (initial:Configuration Q a b) (localSeed:Configuration q a b)
    (mode:Fin q → Fin Q) (firstPaid secondPaid:Nat)
    (globalObs:Configuration Q a b → Int → alpha)
    (localObs:Configuration q a b → Int → alpha)
    (valid:Int → Prop)
    (replay:∀ t≤secondPaid,run S initial (firstPaid+t)=
      ⟨mode (run localBank localSeed t).state,(run localBank localSeed t).tapeA,
        (run localBank localSeed t).tapeB,(run localBank localSeed t).headA,(run localBank localSeed t).headB⟩)
    (factor:∀ c z,globalObs ⟨mode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩ z=localObs c z)
    (left:∀ t≤firstPaid,∀ z,valid z → globalObs (run S initial t) z=globalObs initial z)
    (right:∀ t≤secondPaid,∀ z,valid z → localObs (run localBank localSeed t) z=localObs localSeed z) :
    ∀ t≤firstPaid+secondPaid,∀ z,valid z → globalObs (run S initial t) z=globalObs initial z :=by
  intro t ht z hz
  by_cases early:t≤firstPaid
  · exact left t early z hz
  · let j:=t-firstPaid
    have hj:j≤secondPaid:=by dsimp [j]; omega
    have date:firstPaid+j=t:=by dsimp [j]; omega
    have seam:=replay 0 (Nat.zero_le _)
    rw [Nat.add_zero] at seam
    have atZero:globalObs (run S initial firstPaid) z=localObs localSeed z:=
      (congrArg (fun c=>globalObs c z) seam).trans (factor localSeed z)
    rw [←date,replay j hj,factor]
    exact (right j hj z hz).trans (atZero.symm.trans (left firstPaid le_rfl z hz))

end TwoTapes.Physical.Preparation
