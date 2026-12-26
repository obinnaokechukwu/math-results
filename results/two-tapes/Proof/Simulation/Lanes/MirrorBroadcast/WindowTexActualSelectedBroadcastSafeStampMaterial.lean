module
public import WindowTexActualMovingNextSlotShortDatumMaterial
public import WindowTexActualFirstReturnShortCapPutMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The two older original independently observed A markers
beneath the temporarily writable current outer sentinel. -/
def texActualSelectedBroadcastOlderBitsMaterial {p a : Nat}
    (w : Fin (TexActualSuccessShiftA p a)) : Fin 2×Fin 2 :=
  (stationarySlotPayload (by decide : 0<2) (stationarySlotOld (by decide : 0<2) w),
   @stationaryTaggedSlotLast p (TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) (stationarySlotOld (by decide : 0<2) (stationarySlotOld (by decide : 0<2) w)))

theorem texActualSelectedBroadcastOlderBitsFactorMaterial {p a : Nat}
    (hp : 0<p) (w : Fin (TexActualSuccessShiftA p a)) :
    texActualSelectedBroadcastOlderBitsMaterial w=
      ((texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp w).2.1,
       stationarySlotPayload (by decide : 0<2) (texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp w).1) := by
  unfold texActualSelectedBroadcastOlderBitsMaterial texEpochIncomingSlotProtected
    texOriginalDirectActualAFieldOrder texOriginalDirectOldAFieldOrder texOriginalDirectEndpointOld stationaryTaggedSlotOld stationaryTaggedSlotLast
  simp only [Equiv.coe_fn_mk,texEpochActualSlotSplit,stationarySlotOld_word,stationarySlotPayload_word]

/-- Actual safe template stamp on the current selected
physical carrier. Update only the selected validity digit,
the already reserved short ruler and separate temporary
outer sentinel. Preserve the selected glyph and older
markers; this is not an arbitrary protected-field oracle. -/
def texActualSelectedBroadcastSafeStampMaterial {p a k g : Nat}
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (w : Fin (TexActualSuccessShiftA p a)) (pref lo hi stop : Bool) :
    Fin (TexActualSuccessShiftA p a) :=
  let v:Fin g×Bool:=((texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w lane).1,pref)
  let mid:=texEpochIncomingSlotPut (h:=TexActualDetectorDeepRawA a) hp E lane w v
  let next:=texActualMovingNextSlotShortPutMaterial hw ha hA hp mid lo hi
  stationarySlotWord (if stop then (1:Fin 2) else 0) (stationarySlotOld (by decide : 0<2) next)

theorem texActualSelectedBroadcastSafeStampFieldsMaterial {p a k g : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (w : Fin (TexActualSuccessShiftA p a)) (pref lo hi stop : Bool) :
    let y:=texActualSelectedBroadcastSafeStampMaterial hw ha hA hp E lane w pref lo hi stop
    let datum:=texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E
    texActualMovingStageNavReadMaterial hN hw ha hA hp y=texActualMovingStageNavReadMaterial hN hw ha hA hp w ∧
    texActualDetectorFixedShortRead hp ha hA y=rulerTwoBits lo hi ∧
    stationarySlotPayload (by decide : 0<2) y=(if stop then (1:Fin 2) else 0) ∧
    texActualSelectedBroadcastOlderBitsMaterial y=texActualSelectedBroadcastOlderBitsMaterial w ∧
    datum y lane=((datum w lane).1,pref) ∧
    (∀ j≠lane,datum y j=datum w j) := by
  intro y datum
  let v:Fin g×Bool:=((datum w lane).1,pref)
  let mid:=texEpochIncomingSlotPut (h:=TexActualDetectorDeepRawA a) hp E lane w v
  let next:=texActualMovingNextSlotShortPutMaterial hw ha hA hp mid lo hi
  have putFields:=texEpochIncomingSlotPutFields (h:=TexActualDetectorDeepRawA a) hp E lane w v
  have protectedMid : texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp mid=texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp w := putFields.1
  have midNav := (texActualMovingStageObserversHeldMaterial hN hw ha hA hp mid w protectedMid).2.1
  have nextFields:=texActualMovingNextSlotShortPutFieldsMaterial hN hw ha hA hp mid lo hi
  have raw : stationarySlotOld (by decide : 0<2) y=stationarySlotOld (by decide : 0<2) next :=
    stationarySlotOld_word (by decide : 0<2) _ _
  have navY : texActualMovingStageNavReadMaterial hN hw ha hA hp y=
      texActualMovingStageNavReadMaterial hN hw ha hA hp next := by
    unfold texActualMovingStageNavReadMaterial
    rw [raw]
  have shortY : texActualDetectorFixedShortRead hp ha hA y=texActualDetectorFixedShortRead hp ha hA next := by
    unfold texActualDetectorFixedShortRead
    rw [raw]
  have oldMid : texActualSelectedBroadcastOlderBitsMaterial mid=texActualSelectedBroadcastOlderBitsMaterial w := by
    rw [texActualSelectedBroadcastOlderBitsFactorMaterial hp,texActualSelectedBroadcastOlderBitsFactorMaterial hp,protectedMid]
  have shortIdentity : next=texActualFirstReturnShortCapPutMaterial hp hw ha hA mid lo hi := rfl
  obtain ⟨_,_,_,_,oldOuter,_,_,_⟩:=texActualFirstReturnShortCapPutFieldsMaterial hp h0 hN hw ha hA mid lo hi
  have outer : texSelectedAllocatorAOuter hA hp (stationarySlotOld (by decide : 0<2) next)=
      texSelectedAllocatorAOuter hA hp (stationarySlotOld (by decide : 0<2) mid) := by
    rw [shortIdentity]
    exact oldOuter
  have oldNext : texActualSelectedBroadcastOlderBitsMaterial next=texActualSelectedBroadcastOlderBitsMaterial mid :=
    congrArg (fun t : Fin 2×Fin 2×Fin p×Fin 4×Fin 4=> (t.1,t.2.1)) outer
  have oldY : texActualSelectedBroadcastOlderBitsMaterial y=texActualSelectedBroadcastOlderBitsMaterial next := by
    unfold texActualSelectedBroadcastOlderBitsMaterial
    rw [raw]
  have datumY (j : Fin k) : datum y j=datum next j := by
    unfold datum
    rw [texActualMovingSelectedDatumReadMaterial hp E,texActualMovingSelectedDatumReadMaterial hp E,raw]
  have datumNext (j : Fin k) : datum next j=datum mid j :=
    texActualMovingNextSlotShortPutDatumMaterial hw ha hA hp E mid lo hi j
  refine ⟨navY.trans (nextFields.1.trans midNav),shortY.trans nextFields.2.1,
    stationarySlotPayload_word (by decide : 0<2) _ _,oldY.trans (oldNext.trans oldMid),?_,?_⟩
  · exact (datumY lane).trans ((datumNext lane).trans ((putFields.2 lane).trans (ite_eq_left rfl)))
  · intro j other
    exact (datumY j).trans ((datumNext j).trans ((putFields.2 j).trans (ite_eq_right other)))

end TwoTapes.Physical.Preparation
