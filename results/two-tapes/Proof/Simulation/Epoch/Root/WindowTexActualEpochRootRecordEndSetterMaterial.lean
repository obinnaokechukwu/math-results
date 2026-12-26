module
public import WindowTexActualSharedUnitRawSetterMaterial
public import WindowTexActualEpochRecordLeftGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The root loader's own record terminator is a distinct tagged
physical bit in the chosen shared B carrier. It is neither an outer
lane guide nor the current virtual head mark. The existing native
shared-record writer changes that bit while retaining the actual
old logical tuple, original raw word, header and caller digits. -/
def texActualEpochRootRecordEndReadMaterial {p b g : Nat}
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<g)
    (w : Fin (TexEpochRecordGuideSize g*TexOriginalSharedFrameB p b)) : Fin 2 :=
  stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
    (stationarySlotOld (texEpochRecordGuidePos hg) w))))

def texActualEpochRootRecordEndPutMaterial {p b g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<g)
    (w : Fin (TexEpochRecordGuideSize g*TexOriginalSharedFrameB p b)) (edge : Fin 2) :
    Fin (TexEpochRecordGuideSize g*TexOriginalSharedFrameB p b) :=
  let gr:=texEpochRecordGuidePos hg
  let raw:=stationarySlotOld gr w
  let body:=unitRulerOld hd (unitRulerOld hh (unitRulerOld hr raw))
  stationarySlotWord (stationarySlotPayload gr w)
    (texOriginalSharedRecordPut hp hd hh hr raw (stationaryTaggedSlotData hp body) edge)

/-- Observer of all the original nested B fields except the
author's one intended physical end bit. -/
def texActualEpochRootRecordEndHeldMaterial {p b g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<g)
    (w : Fin (TexEpochRecordGuideSize g*TexOriginalSharedFrameB p b)) :=
  let gr:=texEpochRecordGuidePos hg
  let raw:=stationarySlotOld gr w
  let body:=unitRulerOld hd (unitRulerOld hh (unitRulerOld hr raw))
  (stationarySlotPayload gr w,stationaryTaggedSlotOld hp body,stationaryTaggedSlotData hp body,
    unitRulerBits raw,unitRulerBits (unitRulerOld hr raw),unitRulerBits (unitRulerOld hh (unitRulerOld hr raw)))

theorem texActualEpochRootRecordEndPutFieldsMaterial {p b g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<g)
    (w : Fin (TexEpochRecordGuideSize g*TexOriginalSharedFrameB p b)) (edge : Fin 2) :
    let out:=texActualEpochRootRecordEndPutMaterial hp hd hh hr hg w edge
    texActualEpochRootRecordEndReadMaterial hd hh hr hg out=edge ∧
    texActualEpochRootRecordEndHeldMaterial hp hd hh hr hg out=texActualEpochRootRecordEndHeldMaterial hp hd hh hr hg w ∧
    texEpochRecordLeftRead hg out=texEpochRecordLeftRead hg w := by
  intro out
  let gr:=texEpochRecordGuidePos hg
  let raw:=stationarySlotOld gr w
  let next:=stationarySlotOld gr out
  let body:=unitRulerOld hd (unitRulerOld hh (unitRulerOld hr raw))
  let outBody:=unitRulerOld hd (unitRulerOld hh (unitRulerOld hr next))
  let v:=stationaryTaggedSlotData hp body
  let updated:=texOriginalSharedRecordPut hp hd hh hr raw v edge
  have rawEq : next=updated :=stationarySlotOld_word gr _ _
  obtain ⟨value,caller,token,flags⟩:=texOriginalSharedRecordPutFields hp hd hh hr raw v edge
  have bodyEq : outBody=stationaryTaggedSlotPut hp body v edge := by
    change unitRulerOld hd (unitRulerOld hh (unitRulerOld hr next))=_
    rw [rawEq]
    exact value
  obtain ⟨keptRaw,data,last⟩:=stationaryTaggedSlotPutFields hp body v edge
  have payload : stationarySlotPayload gr out=stationarySlotPayload gr w :=stationarySlotPayload_word gr _ _
  have heldOld : stationaryTaggedSlotOld hp outBody=stationaryTaggedSlotOld hp body := by
    rw [bodyEq]
    exact keptRaw
  have heldData : stationaryTaggedSlotData hp outBody=stationaryTaggedSlotData hp body := by
    rw [bodyEq]
    exact data
  have heldCaller : unitRulerBits next=unitRulerBits raw := by
    rw [rawEq]
    exact caller
  have heldToken : unitRulerBits (unitRulerOld hr next)=unitRulerBits (unitRulerOld hr raw) := by
    rw [rawEq]
    exact token
  have heldFlags : unitRulerBits (unitRulerOld hh (unitRulerOld hr next))=
      unitRulerBits (unitRulerOld hh (unitRulerOld hr raw)) := by
    rw [rawEq]
    exact flags
  refine ⟨?_,?_,?_⟩
  · change stationaryTaggedSlotLast outBody=edge
    rw [bodyEq]
    exact last
  · change (stationarySlotPayload gr out,stationaryTaggedSlotOld hp outBody,stationaryTaggedSlotData hp outBody,
      unitRulerBits next,unitRulerBits (unitRulerOld hr next),unitRulerBits (unitRulerOld hh (unitRulerOld hr next)))=
      (stationarySlotPayload gr w,stationaryTaggedSlotOld hp body,stationaryTaggedSlotData hp body,
      unitRulerBits raw,unitRulerBits (unitRulerOld hr raw),unitRulerBits (unitRulerOld hh (unitRulerOld hr raw)))
    rw [payload,heldOld,heldData,heldCaller,heldToken,heldFlags]
  · unfold texEpochRecordLeftRead
    rw [payload]

end TwoTapes.Physical.Preparation
