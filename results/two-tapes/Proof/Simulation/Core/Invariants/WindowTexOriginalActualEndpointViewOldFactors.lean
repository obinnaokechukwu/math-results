module
public import WindowTexOriginalDirectActualAFieldOrder

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The newly painted endpoint does not alter the previously installed
slot/short ruler or payload. This is the exact physical field order,
not a relation supplied by the caller. -/
theorem texOriginalActualEndpointViewOldFactors {p h : Nat} (hp : 0<p)
    (w : Fin (2*(2*(2*(p*h))))) :
    texOriginalDirectEndpointOld (texOriginalDirectActualAFieldOrder hp w)=
      texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2) w) := by
  exact stationarySlotOld_word (by decide : 0<2) _ _

end TwoTapes.Physical.Preparation
