module
public import WindowTexActualLateProjectedRunJoinMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Read only the two actual physical observer fields and the literal
proper-control address on every tick of an already measured mounted
local bank. Replay changes control only, and the t=0 seam identifies
the same incoming physical configuration. -/
theorem texActualMeasuredMountedOriginalFieldsAndProperMaterial
    {Q n a b:Nat}{α β:Type}
    (S:Table Q a b) (T:Table n a b)
    (reached:Configuration Q a b) (localSeed:Configuration n a b)
    (mode:Fin n→Fin Q) (returned:Fin Q) (paid:Nat)
    (Aobs:Fin a→α) (Bobs:Fin b→β)
    (replay:∀t≤paid,run S reached t=texActualMovingRetagCfgMaterial mode (run T localSeed t))
    (localA:∀t≤paid,∀z,Aobs ((run T localSeed t).tapeA z)=Aobs (localSeed.tapeA z))
    (localB:∀t≤paid,∀z,Bobs ((run T localSeed t).tapeB z)=Bobs (localSeed.tapeB z))
    (away:∀i,mode i≠returned) :
    ∀t≤paid,(∀z,Aobs ((run S reached t).tapeA z)=Aobs (reached.tapeA z)) ∧
      (∀z,Bobs ((run S reached t).tapeB z)=Bobs (reached.tapeB z)) ∧
      (run S reached t).state≠returned :=by
  have seedEq:reached=texActualMovingRetagCfgMaterial mode localSeed:=replay 0 (Nat.zero_le _)
  have sameA:reached.tapeA=localSeed.tapeA:=congrArg Configuration.tapeA seedEq
  have sameB:reached.tapeB=localSeed.tapeB:=congrArg Configuration.tapeB seedEq
  intro t ht
  rw [replay t ht]
  refine ⟨?_,?_,away _⟩
  · intro z
    change Aobs ((run T localSeed t).tapeA z)=Aobs (reached.tapeA z)
    rw [sameA]
    exact localA t ht z
  · intro z
    change Bobs ((run T localSeed t).tapeB z)=Bobs (reached.tapeB z)
    rw [sameB]
    exact localB t ht z

/-- Adjacent actual quiet physical segments retain their original
fields and proper address through the actual summed clock. Middle
is literally the configuration reached at the first measured paid
cut. No second witness, future state, or assumed full execution. -/
theorem texActualAdjacentOriginalFieldsAndProperJoinMaterial
    {Q a b:Nat}{α β:Type}
    (S:Table Q a b) (seed middle:Configuration Q a b)
    (firstPaid secondPaid:Nat) (Aobs:Fin a→α) (Bobs:Fin b→β) (returned:Fin Q)
    (seam:run S seed firstPaid=middle)
    (left:∀t≤firstPaid,(∀z,Aobs ((run S seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      (∀z,Bobs ((run S seed t).tapeB z)=Bobs (seed.tapeB z)) ∧ (run S seed t).state≠returned)
    (right:∀t≤secondPaid,(∀z,Aobs ((run S middle t).tapeA z)=Aobs (middle.tapeA z)) ∧
      (∀z,Bobs ((run S middle t).tapeB z)=Bobs (middle.tapeB z)) ∧ (run S middle t).state≠returned) :
    ∀t≤firstPaid+secondPaid,(∀z,Aobs ((run S seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      (∀z,Bobs ((run S seed t).tapeB z)=Bobs (seed.tapeB z)) ∧ (run S seed t).state≠returned :=by
  have fields:=texActualLateProjectedRunJoinMaterial S seed middle firstPaid secondPaid Aobs Bobs seam
    (fun t ht=>⟨(left t ht).1,(left t ht).2.1⟩)
    (fun t ht=>⟨(right t ht).1,(right t ht).2.1⟩)
  intro t ht
  refine ⟨(fields t ht).1,(fields t ht).2,?_⟩
  by_cases h:t≤firstPaid
  · exact (left t h).2.2
  · let j:=t-firstPaid
    have date:firstPaid+j=t:=by dsimp [j]; omega
    have fit:j≤secondPaid:=by dsimp [j]; omega
    rw [←date,texActualMovingRunAddMaterial,seam]
    exact (right j fit).2.2

end TwoTapes.Physical.Preparation
