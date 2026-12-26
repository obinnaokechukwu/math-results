module
public import WindowTexActualMovingCausalPrefixPacketMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Pure retagging of actual same tape and head fields at a known
literal local mode. -/
theorem texActualPhaseSpliceViewPhysicalEqualityMaterial {q r A B:Nat}
    (x:Configuration q A B) (y:Configuration r A B) (mode:Fin r)
    (state:y.state=mode) (tapeA:x.tapeA=y.tapeA) (tapeB:x.tapeB=y.tapeB)
    (headA:x.headA=y.headA) (headB:x.headB=y.headB):
    phaseSpliceView mode x=y:=by
  cases x
  cases y
  simp_all [phaseSpliceView]

end TwoTapes.Physical.Preparation
