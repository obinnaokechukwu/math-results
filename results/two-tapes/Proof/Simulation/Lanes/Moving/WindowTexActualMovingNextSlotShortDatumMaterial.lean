module
public import WindowTexActualMovingNextSlotShortPutMaterial
public import WindowTexActualEpochIncomingSlotLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual physical incoming datum is the original selected-parent
payload digit after the genuinely verified component permutation. -/
theorem texActualMovingSelectedDatumReadMaterial {p a k g : Nat}
    (hp : 0<p) (E : Fin p≃TexOriginalLogicalRecord k g)
    (w : Fin (TexActualSuccessShiftA p a)) (lane : Fin k) :
    texEpochIncomingSlotDatum hp E w lane=
      E (stationaryTaggedSlotData hp (stationarySlotOld (by decide : 0<2)
        (stationarySlotOld (by decide : 0<2) w))) lane := by
  unfold texEpochIncomingSlotDatum texOriginalDirectActualAFieldOrder
    texOriginalDirectOldAFieldOrder texOriginalDirectEndpointOld
  simp only [texEpochActualSlotSplit,Equiv.coe_fn_mk,stationaryTaggedSlotData,
    stationarySlotOld_word,stationarySlotPayload_word]

/-- Authoring the real next-slot binary short pair changes the
preallocated lower ruler only. The logical incoming tuple remains
the original physical parent payload, not a reconstructed witness. -/
theorem texActualMovingNextSlotShortPutDatumMaterial {p a k g : Nat}
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g)
    (w : Fin (TexActualSuccessShiftA p a)) (lo hi : Bool) (lane : Fin k) :
    texEpochIncomingSlotDatum hp E (texActualMovingNextSlotShortPutMaterial hw ha hA hp w lo hi) lane=
      texEpochIncomingSlotDatum hp E w lane := by
  let raw := stationarySlotOld (by decide : 0<2) w
  let lower := texFixedActualOriginalWidthRead hw ha hA hp raw
  let packed := unitRulerPack hw lower (rulerTwoBits lo hi)
  let new := texFixedSecondAReplace ha hA hp raw packed
  have top : stationarySlotOld (by decide : 0<2)
      (texActualMovingNextSlotShortPutMaterial hw ha hA hp w lo hi)=new :=
    stationarySlotOld_word (by decide : 0<2) _ _
  have keep : stationaryTaggedSlotData hp (stationarySlotOld (by decide : 0<2) new)=
      stationaryTaggedSlotData hp (stationarySlotOld (by decide : 0<2) raw) :=
    (texPreparedChildReplaceRawAFields hA hp raw
      (unitRulerPack ha packed (unitRulerBits (texPreparedChildRawA hA hp raw)))).2.2.2.1
  rw [texActualMovingSelectedDatumReadMaterial hp E,texActualMovingSelectedDatumReadMaterial hp E,top,keep]

end TwoTapes.Physical.Preparation
