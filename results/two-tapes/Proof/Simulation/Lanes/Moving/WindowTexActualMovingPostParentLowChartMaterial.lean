module
public import WindowTexFixedBFrameSlotsActualRuntimePaintedGuides

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual all-slot low observer on the owned parent frame. This is
only the already-painted physical low predicate, not a supplied
success/control state. Other endpoint and origin observers remain
separately held by the actual selected parent certificate. -/
def TexActualMovingPostParentLowChartMaterial {q a b : Nat}
    (A1 : Int) (slots K m : Nat) (low : Fin a→Bool)
    (c : Configuration q a b) : Prop :=
  ∀ j<slots,∀ i<K*m,low (c.tapeA (A1+Int.ofNat (j*(K*m)+i)))=decide (i=0)

theorem texActualMovingPostParentLowChartFromPaintedFrameMaterial {q u a b : Nat}
    (A1 : Int) (slots K m : Nat) (low : Fin a→Bool)
    (putFirst putLater : Fin a→Bool→Bool→Fin a)
    (seed : Configuration 6 a b) (allocated : Configuration q a b)
    (reached : Configuration u a b) (origin : seed.headA=A1)
    (guides : TexFrameSlotsActualPaintedGuides K m putFirst putLater seed slots allocated)
    (readFirst : ∀ y l h,low (putFirst y l h)=l)
    (readLater : ∀ y l h,low (putLater y l h)=l)
    (held : ∀ z,low (reached.tapeA z)=low (allocated.tapeA z)) :
    TexActualMovingPostParentLowChartMaterial A1 slots K m low reached := by
  intro j hj i hi
  let z := seed.headA+Int.ofNat (j*(K*m)+i)
  have exactA : A1+Int.ofNat (j*(K*m)+i)=z := by rw [←origin]
  have h := guides j hj i hi
  change allocated.tapeA z=(if j=0 then putFirst else putLater) (seed.tapeA z)
    (decide (i=0)) (decide (i+1=K*m)) at h
  rw [exactA,held,h]
  by_cases first : j=0
  · rw [ite_eq_left first]
    exact readFirst _ _ _
  · rw [ite_eq_right first]
    exact readLater _ _ _

end TwoTapes.Physical.Preparation
