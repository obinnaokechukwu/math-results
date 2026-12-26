module
public import WindowTexOriginalDirectActualAFieldOrder
public import WindowTexOriginalActualDetectorFieldPrimitiveCore
public import WindowUnaryStationarySourceDrivenCopy
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual selected slot data digit before child staging.
The old physical view is the genuine permutation of the chosen
fixed donor A word; no arithmetic cast of alphabets. -/
def texEpochIncomingSlotDatum {p h k g : Nat} (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g)
    (w : Fin (2*TexOriginalDirectDonorA p h)) (lane : Fin k) : Fin g×Bool :=
  E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld
    (texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp w))) lane

/-- Protect every component underneath the selected tuple, its
record endpoint, and the separately reserved outer endpoint bit.
Template and navigation lenses factor through this actual raw
observer whenever they are independent of the temporary tuple. -/
def texEpochIncomingSlotProtected {p h : Nat} (hp : 0<p)
    (w : Fin (2*TexOriginalDirectDonorA p h)) :=
  let x := texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp w
  let old := texOriginalDirectEndpointOld x
  (stationaryTaggedSlotOld hp old,stationaryTaggedSlotLast old,texOriginalDirectEndpointBit x)

def texEpochIncomingSlotPut {p h k g : Nat} (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (w : Fin (2*TexOriginalDirectDonorA p h)) (v : Fin g×Bool) :
    Fin (2*TexOriginalDirectDonorA p h) :=
  let view := texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
  let x := view w
  let old := texOriginalDirectEndpointOld x
  let dst := texOriginalWriteRetainedTrack E lane v (stationaryTaggedSlotData hp old)
  view.symm (stationarySlotWord (texOriginalDirectEndpointBit x)
    (stationaryTaggedSlotPut hp old dst (stationaryTaggedSlotLast old)))

theorem texEpochIncomingSlotPutFields {p h k g : Nat} (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (w : Fin (2*TexOriginalDirectDonorA p h)) (v : Fin g×Bool) :
    let y := texEpochIncomingSlotPut hp E lane w v
    texEpochIncomingSlotProtected hp y=texEpochIncomingSlotProtected hp w ∧
    (∀ j,texEpochIncomingSlotDatum hp E y j=
      if j=lane then v else texEpochIncomingSlotDatum hp E w j) := by
  intro y
  let view := texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
  let x := view w
  let old := texOriginalDirectEndpointOld x
  let dst := texOriginalWriteRetainedTrack E lane v (stationaryTaggedSlotData hp old)
  have viewEq : view y=stationarySlotWord (texOriginalDirectEndpointBit x)
    (stationaryTaggedSlotPut hp old dst (stationaryTaggedSlotLast old)) :=
    view.apply_symm_apply _
  have rawEq : texOriginalDirectEndpointOld (view y)=
      stationaryTaggedSlotPut hp old dst (stationaryTaggedSlotLast old) := by
    rw [viewEq]
    exact stationarySlotOld_word (by decide : 0<2) _ _
  have edgeEq : texOriginalDirectEndpointBit (view y)=texOriginalDirectEndpointBit x := by
    rw [viewEq]
    exact stationarySlotPayload_word (by decide : 0<2) _ _
  obtain ⟨held,data,last⟩ := stationaryTaggedSlotPutFields hp old dst (stationaryTaggedSlotLast old)
  refine ⟨?_,?_⟩
  · change (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (view y)),
      stationaryTaggedSlotLast (texOriginalDirectEndpointOld (view y)),texOriginalDirectEndpointBit (view y))=_
    rw [rawEq,held,last,edgeEq]
    rfl
  · intro j
    change E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld (view y))) j=_
    rw [rawEq,data]
    exact texOriginalWriteRetainedTrackFields E lane j v (stationaryTaggedSlotData hp old)

theorem texEpochIncomingSlotObserverHeld {p h k g : Nat} {O : Type}
    (hp : 0<p) (E : Fin p≃TexOriginalLogicalRecord k g)
    (lane : Fin k) (obs : Fin (2*TexOriginalDirectDonorA p h)→O)
    (factors : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y → obs x=obs y)
    (w : Fin (2*TexOriginalDirectDonorA p h)) (v : Fin g×Bool) :
    obs (texEpochIncomingSlotPut hp E lane w v)=obs w :=
  factors _ _ (texEpochIncomingSlotPutFields hp E lane w v).1

end TwoTapes.Physical.Preparation
