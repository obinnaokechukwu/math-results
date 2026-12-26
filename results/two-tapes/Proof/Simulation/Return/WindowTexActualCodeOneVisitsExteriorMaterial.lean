module
public import WindowTexOriginalFirstDirectCodeOneOnGuidePlane
public import WindowTexOriginalActualDetectorFieldPrimitiveCore
public import WindowPhysicalConservativePhaseSplice

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The exact guide-plane lift distributes over the literal finite
phase splice. This is pointwise equality of rows, not merely equality
of endpoint behavior. -/
theorem texActualGuideLiftSpliceMaterial {n m a b r : Nat} (gr : 0<r)
    (old : Table n a b) (next : Table m a b)
    (handoff : Fin n) (launch : Fin m) :
    texOriginalFixedGuidePlaneOldTable gr (phaseSpliceTable old next handoff launch)=
      phaseSpliceTable (texOriginalFixedGuidePlaneOldTable gr old)
        (texOriginalFixedGuidePlaneOldTable gr next) handoff launch := by
  funext q x y
  unfold texOriginalFixedGuidePlaneOldTable phaseSpliceTable
  by_cases oldMode : q.val<n
  · simp only [dite_eq_left oldMode]
    split <;> rfl
  · simp only [dite_eq_right oldMode]

/-- Exact actual two-paid return code1 on the full guide plane.
The existing raw measured author's paid visits and whole untouched
exterior are transported by the exact actual guide projection. -/
theorem texActualCodeOneVisitsExteriorMaterial {a b r : Nat}
    (hb : 0<b) (gr : 0<r) (c : Configuration 3 a (r*UnitRulerB b))
    (entry : c.state=0) (Bc : Int) (atB : c.headB=Bc)
    (ownsA ownsB writeOpcode : Int→Prop)
    (owner : ownsA c.headA) (atChild : ownsB Bc) (atOpcode : ownsB (Bc-1))
    (opcodeLease : writeOpcode (Bc-1)) :
    let raw : Table 3 a (UnitRulerB b):=texParentFirstDirectAuthor hb
    let T:=texOriginalFixedGuidePlaneOldTable gr raw
    let R:=run T c
    (∀ t≤2,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    ∀ z,z≠Bc-1→(R 2).tapeB z=c.tapeB z := by
  intro raw T R
  let base:=texOriginalFixedGuidePlaneOldProject gr c
  let V:=run raw base
  obtain ⟨_,_,_,_,_,_,_,_,_,_,visits,_,exterior,_⟩ :=
    texParentFirstDirectAuthorMeasured hb base Bc entry atB ownsA ownsB writeOpcode owner atChild atOpcode opcodeLease
  have projects (t : Nat) : texOriginalFixedGuidePlaneOldProject gr (R t)=V t :=
    (texOriginalFixedGuidePlaneOldRun gr raw c t).1
  refine ⟨?_,?_⟩
  · intro t ht
    have a : (R t).headA=(V t).headA := congrArg Configuration.headA (projects t)
    have b : (R t).headB=(V t).headB := congrArg Configuration.headB (projects t)
    rw [a,b]
    exact visits t ht
  · intro z hz
    have old : stationarySlotOld gr ((R 2).tapeB z)=stationarySlotOld gr (c.tapeB z) :=
      (congrArg (fun v=>v.tapeB z) (projects 2)).trans (exterior z hz)
    have guide := (texOriginalFixedGuidePlaneOldRun gr raw c 2).2 z
    apply (texEpochActualSlotSplit gr).injective
    exact Prod.ext old guide

end TwoTapes.Physical.Preparation
