module
public import WindowTexActualSharedUnitRawSetterMaterial
public import WindowTexActualEpochLaneGuideLens
public import WindowTexOriginalLateDirectActuallyClearsZeroHeader
public import WindowTexSelectedStartupDeepCountFields

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual unit epoch's five root record writes use the same
chosen permanent A tuple and shared stationary B codec. Clear the
old root-owned guide and zero-header planes in each real written
cell, author the first-column left guide and distinct final tagged
RecordEnd from the fixed finite control. No stale bit is read for
position or assumed absent. Retain the original raw B and caller. -/
def texActualEpochUnitRootStationaryReadColumnPutMaterial {a b p h k g : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (D : (Fin (k+1)→Bool)≃Fin h) (readA : Fin a→(Fin k→Fin g×Bool))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (x : Fin (2*TexSelectedAllocatorFullA p a)) (y : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (first : Bool) (edge : Fin 2) : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) :=
  let gr:=texEpochRecordGuidePos hg
  let old:=stationarySlotOld gr y
  let value:=E.symm (readA (texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) x)))
  let raw:=stationarySlotWord (stationarySlotPayload gr y) (texOriginalSharedRecordPut hp hd hh hr old value edge)
  let cleared:=texEpochLaneGuidePutAll D hg raw (fun _=>false)
  let left:=texEpochRecordLeftPut hg cleared first
  texOriginalLateDirectZeroHeaderPut hd hr gr left

theorem texActualEpochUnitRootStationaryReadColumnFieldsMaterial {a b p h k g : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (D : (Fin (k+1)→Bool)≃Fin h) (readA : Fin a→(Fin k→Fin g×Bool))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (x : Fin (2*TexSelectedAllocatorFullA p a)) (y : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (first : Bool) (edge : Fin 2) :
    let gr:=texEpochRecordGuidePos hg
    let out:=texActualEpochUnitRootStationaryReadColumnPutMaterial ha0 hN hw ha hA hp hd hh hr hg D readA E x y first edge
    let body:=fun w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)=>
      unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr w)))
    let headWord:=unitRulerOld hr (stationarySlotOld gr out)
    (∀ j,texActualSharedUnitLaneMaterial hp hd hh hr gr E out j=
      readA (texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) x)) j) ∧
    stationaryTaggedSlotLast (body out)=edge ∧ texEpochRecordLeftRead hg out=first ∧
    (∀ j,texEpochLaneGuideRead D hg out j=false) ∧
    texActualSharedUnitTokenMaterial hr gr out=false ∧
    rulerLowBit (texHeaderFlags hd headWord)=false ∧ rulerHighBit (texHeaderFlags hd headWord)=false ∧
    stationaryTaggedSlotOld hp (body out)=stationaryTaggedSlotOld hp (body y) ∧
    unitRulerBits (stationarySlotOld gr out)=unitRulerBits (stationarySlotOld gr y) := by
  intro gr out body headWord
  let old:=stationarySlotOld gr y
  let value:=E.symm (readA (texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) x)))
  let updated:=texOriginalSharedRecordPut hp hd hh hr old value edge
  let raw:=stationarySlotWord (stationarySlotPayload gr y) updated
  let cleared:=texEpochLaneGuidePutAll D hg raw (fun _=>false)
  let left:=texEpochRecordLeftPut hg cleared first
  have rawEq : stationarySlotOld gr raw=updated :=stationarySlotOld_word gr _ _
  obtain ⟨writeBody,caller,_,_⟩:=texOriginalSharedRecordPutFields hp hd hh hr old value edge
  have rawBody : body raw=stationaryTaggedSlotPut hp (body y) value edge :=by
    change unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr raw)))=_
    rw [rawEq]
    exact writeBody
  have clearFields:=texEpochLaneGuidePutAllFields D hg raw (fun _=>false)
  have leftFields:=texEpochRecordLeftPutFields hg cleared first
  have rawLeft : stationarySlotOld gr left=stationarySlotOld gr raw :=leftFields.2.2.trans clearFields.2.2.1
  have leftBody : body left=body raw :=congrArg (fun w=>unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w))) rawLeft
  obtain ⟨zero,low,high,bodyKeep,callerKeep,payloadKeep⟩:=texOriginalLateDirectZeroHeaderPutFields hd hr gr left
  have payloadSame : stationarySlotPayload gr out=stationarySlotPayload gr left :=payloadKeep
  have completeBody : body out=body left :=bodyKeep
  have chart : body out=stationaryTaggedSlotPut hp (body y) value edge :=completeBody.trans (leftBody.trans rawBody)
  obtain ⟨oldHeld,data,tag⟩:=stationaryTaggedSlotPutFields hp (body y) value edge
  refine ⟨?_,?_,?_,?_,zero,low,high,?_,?_⟩
  · intro j
    change E (stationaryTaggedSlotData hp (body out)) j=_
    rw [chart,data]
    exact congrFun (E.apply_symm_apply _) j
  · rw [chart]
    exact tag
  · have same : texEpochRecordLeftRead hg out=texEpochRecordLeftRead hg left :=by
      unfold texEpochRecordLeftRead
      change decide (stationarySlotPayload (by decide : 0<2) (stationarySlotPayload gr out)=(1:Fin 2))=
        decide (stationarySlotPayload (by decide : 0<2) (stationarySlotPayload gr left)=(1:Fin 2))
      rw [payloadSame]
    exact same.trans leftFields.1
  · intro j
    have guideSame : texEpochRecordGuideRead hg out=texEpochRecordGuideRead hg left :=by
      unfold texEpochRecordGuideRead
      change stationarySlotOld (by decide : 0<2) (stationarySlotPayload gr out)=
        stationarySlotOld (by decide : 0<2) (stationarySlotPayload gr left)
      rw [payloadSame]
    unfold texEpochLaneGuideRead
    rw [guideSame,leftFields.2.1]
    exact clearFields.1 j
  · rw [chart]
    exact oldHeld
  · exact callerKeep.trans ((congrArg unitRulerBits rawLeft).trans ((congrArg unitRulerBits rawEq).trans caller))

end TwoTapes.Physical.Preparation
