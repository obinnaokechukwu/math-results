module
public import WindowTexOriginalFixedGuidePlaneOldRun

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Primitive physical retag and raw projection commute at abstract
carrier sizes. State and both heads, and actual entire A tape,
are not changed by this old-word projection. -/
theorem texActualFixedGuidePlanePrimitiveRetagFields {q Q a b r : Nat}
    (hr : 0<r) (c : Configuration q a (r*b)) (mode : Fin Q) :
    let seed : Configuration Q a (r*b):=⟨mode,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let old:=texOriginalFixedGuidePlaneOldProject hr seed
    old.state=mode ∧ old.tapeA=c.tapeA ∧ old.headA=c.headA ∧ old.headB=c.headB := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
