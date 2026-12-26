module
public import WindowTexActualR6MovingPrefixStaticMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal saver producing stop routes directly into actual moving
incoming, with proper-prefix firstness and the seed's observed
finite value zero (all-lane phase wrapper retains this value). -/
theorem texActualR6MovingSaverDescriptorModesMaterial {q a b:Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (prep:TexActualR6MovingPreparationBanksMaterial W.lanes a b)
    (incoming:Table (texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1+1)) a b)
    (seed:Configuration (texOriginalActualAllMovingSaverCount W.lanes) a b)
    (start:seed.state.val=0) (paid:Nat)
    (early:∀ t<paid,(run prep.saver seed t).state≠texOriginalActualAllMovingSaverStop W.lanes)
    (hit:(run prep.saver seed paid).state=texOriginalActualAllMovingSaverStop W.lanes) :
    let bank:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W prep incoming (2:Fin 4)
    let retag:=texActualR6MovingRangeSubRetagMaterial q W bank.range bank.off bank.room bank.exit
    retag seed.state=texActualR6MovingSaverModeMaterial q W ∧
    retag (run prep.saver seed paid).state=texActualR6MovingIncomingModeMaterial q W ∧
    ∀ t<paid,bank.exit (run prep.saver seed t).state=none :=by
  intro bank retag
  have nStop:seed.state≠texOriginalActualAllMovingSaverStop W.lanes:=by
    intro eq
    have h:=congrArg Fin.val eq
    change seed.state.val=14*(W.lanes-1)+13 at h
    omega
  refine ⟨?_,?_,?_⟩
  · unfold retag texActualR6MovingRangeSubRetagMaterial
    change (match (if seed.state=texOriginalActualAllMovingSaverStop W.lanes then some (texActualR6MovingIncomingModeMaterial q W) else none) with
      | some target=>target
      | none=>texActualR6MovingRangeSubModeMaterial q W bank.range bank.off bank.room seed.state)=_
    rw [ite_eq_right nStop]
    change texActualR6MovingRangeSubModeMaterial q W bank.range bank.off bank.room seed.state=texActualR6MovingSaverModeMaterial q W
    unfold texActualR6MovingRangeSubModeMaterial texActualR6MovingSaverModeMaterial
    change texActualR6CoreModeMaterial q W 9 _=texActualR6CoreModeMaterial q W 9 _
    apply congrArg (texActualR6CoreModeMaterial q W 9)
    apply Fin.ext
    change 48+seed.state.val=48
    rw [start,Nat.add_zero]
  · rw [hit]
    unfold retag texActualR6MovingRangeSubRetagMaterial
    change (match (if texOriginalActualAllMovingSaverStop W.lanes=texOriginalActualAllMovingSaverStop W.lanes then
      some (texActualR6MovingIncomingModeMaterial q W) else none) with
      | some target=>target
      | none=>_) = _
    rw [ite_eq_left rfl]
  · intro t ht
    change (if (run prep.saver seed t).state=texOriginalActualAllMovingSaverStop W.lanes then
      some (texActualR6MovingIncomingModeMaterial q W) else none)=none
    rw [ite_eq_right (early t ht)]

/-- Both actual signed incoming terminals produce the same physical
range17 entry, preserving the distinct local signed readback data. -/
theorem texActualR6MovingIncomingDescriptorModesMaterial {q a b:Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (prep:TexActualR6MovingPreparationBanksMaterial W.lanes a b)
    (incoming:Table (texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1+1)) a b)
    (seed:Configuration (texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1+1)) a b)
    (start:seed.state.val=0) (paid:Nat)
    (early:∀ t<paid,(run incoming seed t).state≠texActualR6MovingIncomingPositiveStopMaterial W.lanes ∧
      (run incoming seed t).state≠texActualR6MovingIncomingNegativeStopMaterial W.lanes)
    (hit:(run incoming seed paid).state=texActualR6MovingIncomingPositiveStopMaterial W.lanes ∨
      (run incoming seed paid).state=texActualR6MovingIncomingNegativeStopMaterial W.lanes) :
    let bank:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W prep incoming (3:Fin 4)
    let retag:=texActualR6MovingRangeSubRetagMaterial q W bank.range bank.off bank.room bank.exit
    retag seed.state=texActualR6MovingIncomingModeMaterial q W ∧
    retag (run incoming seed paid).state=texActualR6MovingChildEntryModeMaterial q W ∧
    ∀ t<paid,bank.exit (run incoming seed t).state=none :=by
  intro bank retag
  have np:seed.state≠texActualR6MovingIncomingPositiveStopMaterial W.lanes:=by
    intro eq
    have h:=congrArg Fin.val eq
    change seed.state.val=texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1)+
      (texActualMovingIncomingUniformCountMaterial W.lanes-2) at h
    have size:2<texActualMovingIncomingUniformCountMaterial W.lanes:=by unfold texActualMovingIncomingUniformCountMaterial; omega
    omega
  have nn:seed.state≠texActualR6MovingIncomingNegativeStopMaterial W.lanes:=by
    intro eq
    have h:=congrArg Fin.val eq
    change seed.state.val=texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1)+
      (texActualMovingIncomingUniformCountMaterial W.lanes-1) at h
    have size:1<texActualMovingIncomingUniformCountMaterial W.lanes:=by unfold texActualMovingIncomingUniformCountMaterial; omega
    omega
  have no:¬(seed.state=texActualR6MovingIncomingPositiveStopMaterial W.lanes∨seed.state=texActualR6MovingIncomingNegativeStopMaterial W.lanes):=fun h=>h.elim np nn
  refine ⟨?_,?_,?_⟩
  · unfold retag texActualR6MovingRangeSubRetagMaterial
    change (match (if seed.state=texActualR6MovingIncomingPositiveStopMaterial W.lanes∨seed.state=texActualR6MovingIncomingNegativeStopMaterial W.lanes then
      some (texActualR6MovingChildEntryModeMaterial q W) else none) with
      | some target=>target
      | none=>texActualR6MovingRangeSubModeMaterial q W bank.range bank.off bank.room seed.state)=_
    rw [ite_eq_right no]
    change texActualR6MovingRangeSubModeMaterial q W bank.range bank.off bank.room seed.state=texActualR6MovingIncomingModeMaterial q W
    unfold texActualR6MovingRangeSubModeMaterial texActualR6MovingIncomingModeMaterial
    change texActualR6CoreModeMaterial q W 16 _=texActualR6CoreModeMaterial q W 16 _
    apply congrArg (texActualR6CoreModeMaterial q W 16)
    apply Fin.ext
    change 0+seed.state.val=0
    rw [start,Nat.add_zero]
  · unfold retag texActualR6MovingRangeSubRetagMaterial
    change (match (if (run incoming seed paid).state=texActualR6MovingIncomingPositiveStopMaterial W.lanes∨
      (run incoming seed paid).state=texActualR6MovingIncomingNegativeStopMaterial W.lanes then
      some (texActualR6MovingChildEntryModeMaterial q W) else none) with
      | some target=>target
      | none=>_) = _
    rw [ite_eq_left hit]
  · intro t ht
    change (if (run incoming seed t).state=texActualR6MovingIncomingPositiveStopMaterial W.lanes∨
      (run incoming seed t).state=texActualR6MovingIncomingNegativeStopMaterial W.lanes then
      some (texActualR6MovingChildEntryModeMaterial q W) else none)=none
    exact ite_eq_right (fun h=>h.elim (early t ht).1 (early t ht).2)

end TwoTapes.Physical.Preparation
