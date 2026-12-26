module
public import WindowTexActualSuccessShiftCapPairMaterial
public import WindowTexOriginalDirectActualAFieldOrder

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual external slot cap is the original physical endpoint
bit retained by the selected temporary incoming-lane word update. -/
theorem texEpochIncomingWindowCapFactors {p a : Nat} (hp : 0<p)
    (x y : Fin (TexActualSuccessShiftA p a))
    (held : texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y) :
    texEpochSlotOneWindowCap x=texEpochSlotOneWindowCap y := by
  have e := congrArg (fun t=>t.2.2) held
  change texOriginalDirectEndpointBit (texOriginalDirectActualAFieldOrder
    (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp x)=
    texOriginalDirectEndpointBit (texOriginalDirectActualAFieldOrder
      (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp y) at e
  rw [texOriginalDirectActualAFieldOrderEndpoint hp x,texOriginalDirectActualAFieldOrderEndpoint hp y] at e
  unfold texEpochSlotOneWindowCap
  rw [e]

end TwoTapes.Physical.Preparation
