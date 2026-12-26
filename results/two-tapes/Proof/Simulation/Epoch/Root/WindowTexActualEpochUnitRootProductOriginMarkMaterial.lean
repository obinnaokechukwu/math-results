module
public import WindowTexActualRootSelectedPermanentGuideFieldsMaterial
public import WindowTexFixedActualSecondCountCodec

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual current root origin writer on the common permanent
tuple times independent epoch-guide carrier. Use the genuine
selected permanent-field put, retaining its true guide tuple;
then set the short one-cell gate in the same physical A word.
All root input symbols are unchanged. -/
def texActualEpochUnitRootProductOriginMarkPutMaterial {perm guides p k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (EP : Fin perm≃(Fin k→Fin g×Bool))
    (w : Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))) :
    Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) :=
  let read:=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
  let marked:=texActualRootSelectedPermanentPutMaterial ha0 hN hw ha hA hp EP w (fun j=>((read w j).1,true))
  let gr : 0<2:=by decide
  let raw:=stationarySlotOld gr marked
  let second:=texFixedSecondARead ha hA hp raw
  let next:=unitRulerPack hw (unitRulerOld hw second) (rulerTwoBits true true)
  stationarySlotWord (stationarySlotPayload gr marked) (texFixedSecondAReplace ha hA hp raw next)

theorem texActualEpochUnitRootProductOriginMarkFieldsMaterial {perm guides p k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (w : Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))) :
    let out:=texActualEpochUnitRootProductOriginMarkPutMaterial ha0 hN hw ha hA hp EP w
    let read:=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
    let guide:=texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG
    let short:=fun v : Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))=>
      unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) v))
    (∀ j,read out j=((read w j).1,true)) ∧ guide out=guide w ∧
    rulerLowBit (short out)=true ∧ rulerHighBit (short out)=true := by
  intro out read guide short
  let marked:=texActualRootSelectedPermanentPutMaterial ha0 hN hw ha hA hp EP w (fun j=>((read w j).1,true))
  let gr : 0<2:=by decide
  let raw:=stationarySlotOld gr marked
  let second:=texFixedSecondARead ha hA hp raw
  let next:=unitRulerPack hw (unitRulerOld hw second) (rulerTwoBits true true)
  let final:=texFixedSecondAReplace ha hA hp raw next
  have outer : stationarySlotOld gr out=final :=stationarySlotOld_word gr _ _
  have finalRead : texFixedSecondARead ha hA hp final=next :=
    texFixedSecondAReplaceRead ha hA hp raw next
  have sameWidth : texFixedActualOriginalWidthRead hw ha hA hp final=texFixedActualOriginalWidthRead hw ha hA hp raw :=by
    change unitRulerOld hw (texFixedSecondARead ha hA hp final)=unitRulerOld hw second
    rw [finalRead]
    exact (unitRulerPackFields hw (unitRulerOld hw second) _).1
  have sameDeep : texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp out=
      texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp marked :=by
    unfold texActualRootSelectedDeepAReadMaterial texSelectedStartupDeepA texSelectedAllocatorNavRead
    rw [outer,sameWidth]
  obtain ⟨perm,guideEq,_⟩:=texActualRootSelectedPermanentPutFieldsMaterial ha0 hN hw ha hA hp EP EG w (fun j=>((read w j).1,true))
  have readEq : read out=read marked :=congrArg (texActualEpochPermanentReadMaterial EP) sameDeep
  have guideSame : guide out=guide marked :=congrArg (texActualEpochGuideReadMaterial EG) sameDeep
  have bits : short out=rulerTwoBits true true :=by
    change unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld gr out))=_
    rw [outer,finalRead]
    exact (unitRulerPackFields hw (unitRulerOld hw second) _).2
  refine ⟨fun j=>congrFun (readEq.trans perm) j,guideSame.trans guideEq,?_,?_⟩
  · rw [bits]; exact (rulerTwoBitsRead true true).1
  · rw [bits]; exact (rulerTwoBitsRead true true).2

end TwoTapes.Physical.Preparation
