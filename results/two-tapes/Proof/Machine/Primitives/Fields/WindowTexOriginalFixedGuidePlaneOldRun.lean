module
public import WindowUnaryStationarySlotPayloadCodec

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The fixed B guide bank uses a once-selected plane of the literal
stationary-slot codec, not a different unit-ruler alphabet.
Every old write is lifted to the unchanged same-address guide
and the exact new old word. Both heads and the paid clock agree. -/
def texOriginalFixedGuidePlaneOldTable {q a b r : Nat}
    (hr : 0<r) (T : Table q a b) : Table q a (r*b) :=
  fun mode l r =>
    let row := T mode l (stationarySlotOld hr r)
    ⟨row.state,row.writeA,
      stationarySlotWord (stationarySlotPayload hr r) row.writeB,
      row.moveA,row.moveB⟩

def texOriginalFixedGuidePlaneOldProject {q a b r : Nat} (hr : 0<r)
    (x : Configuration q a (r*b)) : Configuration q a b :=
  ⟨x.state,x.tapeA,(fun z => stationarySlotOld hr (x.tapeB z)),x.headA,x.headB⟩

private theorem texOriginalFixedGuidePlaneOldBWrite {b r : Nat} (hr : 0<r)
    (t : Int → Fin (r*b)) (p : Int) (r : Fin b) :
    (fun z => stationarySlotOld hr
      (overwrite t p (stationarySlotWord (stationarySlotPayload hr (t p)) r) z))=
      overwrite (fun z => stationarySlotOld hr (t z)) p r := by
  funext z
  by_cases same : z=p
  · subst z
    simp only [overwrite,ite_true]
    exact stationarySlotOld_word hr _ _
  · simp only [overwrite,ite_eq_right same]

theorem texOriginalFixedGuidePlaneOldStep {q a b r : Nat} (hr : 0<r) (T : Table q a b)
    (x : Configuration q a (r*b)) :
    texOriginalFixedGuidePlaneOldProject hr (step (texOriginalFixedGuidePlaneOldTable hr T) x)=
      step T (texOriginalFixedGuidePlaneOldProject hr x) := by
  let row := T x.state (x.tapeA x.headA) (stationarySlotOld hr (x.tapeB x.headB))
  change (⟨row.state,overwrite x.tapeA x.headA row.writeA,
    (fun z => stationarySlotOld hr (overwrite x.tapeB x.headB
      (stationarySlotWord (stationarySlotPayload hr (x.tapeB x.headB)) row.writeB) z)),
    x.headA+row.moveA.delta,x.headB+row.moveB.delta⟩ : Configuration q a b)=
    ⟨row.state,overwrite x.tapeA x.headA row.writeA,
      overwrite (fun z => stationarySlotOld hr (x.tapeB z)) x.headB row.writeB,
      x.headA+row.moveA.delta,x.headB+row.moveB.delta⟩
  rw [texOriginalFixedGuidePlaneOldBWrite hr]

/-- Every consult and underlying regular row of the original
deterministic old physical table is run at the original speed.
The genuinely authored guide values (not assumed fresh) persist at
all physical positions until a separate guide writer is installed. -/
theorem texOriginalFixedGuidePlaneOldRun {q a b r : Nat} (hr : 0<r) (T : Table q a b)
    (x : Configuration q a (r*b)) :
    ∀ t, let R := run (texOriginalFixedGuidePlaneOldTable hr T) x
      texOriginalFixedGuidePlaneOldProject hr (R t)=run T (texOriginalFixedGuidePlaneOldProject hr x) t ∧
      ∀ z, stationarySlotPayload hr ((R t).tapeB z)=
        stationarySlotPayload hr (x.tapeB z) := by
  intro t
  induction t with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ t ih =>
    let u := run (texOriginalFixedGuidePlaneOldTable hr T) x t
    let row := T u.state (u.tapeA u.headA) (stationarySlotOld hr (u.tapeB u.headB))
    constructor
    · change texOriginalFixedGuidePlaneOldProject hr (step (texOriginalFixedGuidePlaneOldTable hr T) u)=
        step T (run T (texOriginalFixedGuidePlaneOldProject hr x) t)
      exact (texOriginalFixedGuidePlaneOldStep hr T u).trans (congrArg (step T) ih.1)
    · intro z
      change stationarySlotPayload hr (overwrite u.tapeB u.headB
        (stationarySlotWord (stationarySlotPayload hr (u.tapeB u.headB)) row.writeB) z)=_
      by_cases here : z=u.headB
      · subst z
        simp only [overwrite]
        exact (stationarySlotPayload_word hr _ _).trans (ih.2 u.headB)
      · simp only [overwrite,ite_eq_right here]
        exact ih.2 z

end TwoTapes.Physical.Preparation
