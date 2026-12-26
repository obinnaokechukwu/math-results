module
public import WindowUnaryStationarySlotPayloadCodec
public import WindowPhysicalUnitRulerCodec
public import WindowTexOriginalActualDetectorFieldPrimitiveCore
public import WindowTexOriginalWindowCopybackActualLaneFields

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A true selected-lane copy consumes the dedicated endpoint plane.
It writes the selected record component to the old data view, leaving the
old stationary last (which may be an ancestor observation) and the new
endpoint unchanged. Never read the stale old bit for motion. -/
def texOriginalDirectEndpointSelectedStageTable {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (lane : Fin k) :
    Table 2 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b) :=
  fun q x y =>
    if q=0 then
      let raw : Fin (2*(p*h)) := texOriginalDirectEndpointOld (a:=2*(p*h)) x
      let edge : Fin 2 := texOriginalDirectEndpointBit (a:=2*(p*h)) x
      let payload : Fin p := texOriginalWriteRetainedTrack (p:=p) (k:=k) (g:=g) E lane
        (texSharedWindowLaneWord (p:=p) (b:=b) (k:=k) (g:=g) hp hd hh hr E y lane)
        (stationaryTaggedSlotData (p:=p) (h:=h) hp raw)
      let w : Fin (TexOriginalDirectEndpointA (2*(p*h))) :=
        stationarySlotWord (p:=2) (h:=2*(p*h)) edge
          (stationaryTaggedSlotPut (p:=p) (h:=h) hp raw payload (stationaryTaggedSlotLast (p:=p) (h:=h) raw))
      ⟨if edge=1 then 1 else 0,w,y,if edge=1 then .stay else .right,if edge=1 then .stay else .right⟩
    else ⟨q,x,y,.stay,.stay⟩

end TwoTapes.Physical.Preparation
