module
public import WindowTexChildHeaderPackedClassifier

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- This carrier is fixed before execution. A descendant uses the same
fields at different physical addresses, not these fields over themselves. -/
abbrev TexOriginalSharedFrameB (p b : Nat) :=
  UnitRulerB (TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))

end TwoTapes.Physical.Preparation
