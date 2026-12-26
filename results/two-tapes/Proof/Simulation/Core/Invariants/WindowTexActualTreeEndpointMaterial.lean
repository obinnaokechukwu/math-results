module
public import UpperPhysicalClockTreeFold

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Schedule

/-- Root absolute clock, in the original ClockTree constructor,
not a chosen elapsed surrogate. -/
def texActualTreeBegin : ClockTree→Nat
  | .leaf beginAt _ => beginAt
  | .fork beginAt _ _ _ _ _ => beginAt

def texActualTreeStop : ClockTree→Nat
  | .leaf _ stopAt => stopAt
  | .fork _ stopAt _ _ _ _ => stopAt

theorem texActualTreeElapsedAbsolute (tree : ClockTree) :
    tree.elapsed=texActualTreeStop tree-texActualTreeBegin tree := by
  cases tree <;> rfl

end TwoTapes.Physical.Preparation
