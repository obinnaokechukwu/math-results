module
public import WindowTexActualSelectedAllocatorNavA
public import WindowTexActualDetectorDonorHeaderFields
public import WindowTexActualEpochIncomingSlotLens
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual current allocator's existing deep A word, below
its parent-selected payload, header and two endpoint digits. -/
abbrev TexActualDetectorDeepRawA (a : Nat) :=
  ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))

/-- The actual selected allocator and the literal detector donor
are the very same finite carrier. The complete P has one existing
outer endpoint digit, so its A type is twice either. -/
theorem texActualDetectorSelectedAllocatorShape (p a : Nat) :
    TexSelectedAllocatorFullA p a=TexOriginalDirectDonorA p (TexActualDetectorDeepRawA a) := rfl

/-- The actual selected incoming lane update retains the complete
old physical donor header; the field-order permutation merely
moves the chosen payload past the stationary endpoint bit. -/
theorem texActualDetectorIncomingProtectedHeader {p h : Nat} (hp : 0<p)
    (w : Fin (2*TexOriginalDirectDonorA p h)) :
    stationarySlotOld (by decide : 0<2) (texEpochIncomingSlotProtected hp w).1 =
      texOriginalDirectDonorField hp (stationarySlotOld (by decide : 0<2) w) := by
  simp only [texEpochIncomingSlotProtected,texOriginalDirectDonorField,
    texOriginalDirectActualAFieldOrder,texOriginalDirectOldAFieldOrder,
    texEpochActualSlotSplit,texOriginalDirectEndpointOld,Equiv.coe_fn_mk,
    stationaryTaggedSlotOld,stationarySlotOld_word]

/-- The actual selected short pair is read through the native
second-count codec of the parent's fixed physical allocator,
not an additional ruler, ghost counter or alternate carrier. -/
def texActualDetectorFixedShortRead {p a : Nat}
    (hp : 0<p) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a)
    (w : Fin (2*TexSelectedAllocatorFullA p a)) : Fin 4 :=
  unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w))

theorem texActualDetectorFixedShortReadFactors {p a : Nat}
    (hp : 0<p) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a)
    (x y : Fin (2*TexSelectedAllocatorFullA p a))
    (held : texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp x =
      texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp y) :
    texActualDetectorFixedShortRead hp ha hA x=texActualDetectorFixedShortRead hp ha hA y := by
  have header (z : Fin (2*TexSelectedAllocatorFullA p a)) :
      texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) z)=
        texHeaderBody hA (stationarySlotOld (by decide : 0<2)
          (texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp z).1) := by
    change texHeaderBody hA (texOriginalDirectDonorField hp (stationarySlotOld (by decide : 0<2) z))=_
    rw [texActualDetectorIncomingProtectedHeader hp z]
  unfold texActualDetectorFixedShortRead texFixedSecondARead
  rw [header x,header y,held]

/-- The actual low/high ruler observations used for the saved m
prefix recovery factor through exactly the verified selected
incoming datum's protected observer. -/
theorem texActualDetectorFixedShortLowHighFactors {p a : Nat}
    (hp : 0<p) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) :
    (∀ x y : Fin (2*TexSelectedAllocatorFullA p a),
      texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp x=
        texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp y →
      rulerLowBit (texActualDetectorFixedShortRead hp ha hA x)=rulerLowBit (texActualDetectorFixedShortRead hp ha hA y)) ∧
    (∀ x y : Fin (2*TexSelectedAllocatorFullA p a),
      texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp x=
        texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp y →
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA x)=rulerHighBit (texActualDetectorFixedShortRead hp ha hA y)) := by
  constructor
  · intro x y held
    exact congrArg rulerLowBit (texActualDetectorFixedShortReadFactors hp ha hA x y held)
  · intro x y held
    exact congrArg rulerHighBit (texActualDetectorFixedShortReadFactors hp ha hA x y held)

end TwoTapes.Physical.Preparation
