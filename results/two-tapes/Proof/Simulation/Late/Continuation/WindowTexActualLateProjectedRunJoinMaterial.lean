module
public import WindowTexActualLateProjectedRowRunCustodyMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Two genuinely measured adjacent prefixes on one literal table
hold both selected observations throughout their actual summed
clock. The second physical seed is exactly the first reached state. -/
theorem texActualLateProjectedRunJoinMaterial {Q a b : Nat} {α β : Type}
    (S : Table Q a b) (seed middle : Configuration Q a b) (firstPaid secondPaid : Nat)
    (Aobs : Fin a→α) (Bobs : Fin b→β) (seam : run S seed firstPaid=middle)
    (left : ∀ t≤firstPaid,(∀ z,Aobs ((run S seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      (∀ z,Bobs ((run S seed t).tapeB z)=Bobs (seed.tapeB z)))
    (right : ∀ t≤secondPaid,(∀ z,Aobs ((run S middle t).tapeA z)=Aobs (middle.tapeA z)) ∧
      (∀ z,Bobs ((run S middle t).tapeB z)=Bobs (middle.tapeB z))) :
    ∀ t≤firstPaid+secondPaid,(∀ z,Aobs ((run S seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      (∀ z,Bobs ((run S seed t).tapeB z)=Bobs (seed.tapeB z)) := by
  intro t ht
  by_cases early : t≤firstPaid
  · exact left t early
  · let d:=t-firstPaid
    have date : firstPaid+d=t := by dsimp [d]; omega
    have bound : d≤secondPaid := by dsimp [d]; omega
    have endLeft:=left firstPaid le_rfl
    rw [seam] at endLeft
    rw [←date,texActualMovingRunAddMaterial,seam]
    exact ⟨fun z=>(right d bound).1 z |>.trans (endLeft.1 z),
      fun z=>(right d bound).2 z |>.trans (endLeft.2 z)⟩

end TwoTapes.Physical.Preparation
