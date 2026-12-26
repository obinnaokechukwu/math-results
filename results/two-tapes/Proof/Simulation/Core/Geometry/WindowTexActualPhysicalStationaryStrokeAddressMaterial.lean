module
public import TwoTapes.Physical

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual signed stationary stroke address from the literal physical
motion in the recovered source-left bank. This is a new explicit
helper, not an assertion about any missing historical module. -/
def texActualPhysicalStationaryStrokeAddr (z : Int) (back : Bool) (i : Nat) : Int :=
  if back then z-Int.ofNat i else z+Int.ofNat i

theorem texActualPhysicalStationaryStrokeAddrRows (z : Int) (i : Nat) :
    texActualPhysicalStationaryStrokeAddr z false i=z+Int.ofNat i ∧
    texActualPhysicalStationaryStrokeAddr z true i=z-Int.ofNat i := by
  exact ⟨rfl,rfl⟩

end TwoTapes.Physical.Preparation
