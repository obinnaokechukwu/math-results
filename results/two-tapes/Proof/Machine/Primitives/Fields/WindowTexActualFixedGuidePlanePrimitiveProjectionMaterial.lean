module
public import WindowTexOriginalFixedGuidePlaneOldRun

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Primitive projection retains the complete A tape. Prove this
at abstract carrier types; no expanded arithmetic alphabet is
reduced at the later actual physical callsite. -/
theorem texActualFixedGuidePlaneOldProjectTapeA {q a b r : Nat}
    (hr : 0<r) (c : Configuration q a (r*b)) :
    (texOriginalFixedGuidePlaneOldProject hr c).tapeA=c.tapeA := rfl

end TwoTapes.Physical.Preparation
