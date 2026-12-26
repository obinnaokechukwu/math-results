module
public import WindowUnaryStationarySlotPayloadCodec
public import WindowTexActualDetectorDonorHeaderFields
public import WindowTexOriginalDirectSuffixSelectedLaneStageRow
public import WindowTexOriginalDirectEndpointReservedATableMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texOriginalDirectEndpointSelectedStageRow {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (lane : Fin k)
    (x : Fin (TexOriginalDirectEndpointA (2*(p*h)))) (y : Fin (TexOriginalSharedFrameB p b)) :
    let r := texOriginalDirectEndpointSelectedStageTable hp hd hh hr E lane 0 x y
    let raw := texOriginalDirectEndpointOld x
    let edge := texOriginalDirectEndpointBit x
    let payload := texOriginalWriteRetainedTrack E lane (texSharedWindowLaneWord hp hd hh hr E y lane)
      (stationaryTaggedSlotData hp raw)
    r.state=(if edge=1 then 1 else 0) ∧ r.writeB=y ∧
    texOriginalDirectEndpointBit r.writeA=edge ∧
    texOriginalDirectEndpointOld r.writeA=stationaryTaggedSlotPut hp raw payload (stationaryTaggedSlotLast raw) ∧
    r.moveA=(if edge=1 then .stay else .right) ∧ r.moveB=(if edge=1 then .stay else .right) := by
  intro r raw edge payload
  refine ⟨rfl,rfl,?_,?_,rfl,rfl⟩
  · exact stationarySlotPayload_word (by decide) _ _
  · exact stationarySlotOld_word (by decide) _ _

end TwoTapes.Physical.Preparation
