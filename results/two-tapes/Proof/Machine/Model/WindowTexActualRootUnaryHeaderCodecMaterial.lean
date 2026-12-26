module
public import WindowTexActualSharedUnitRawSetterMaterial
public import WindowTexChildHeaderPackedClassifier
public import WindowTexActualEpochRecordLeftGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual original header word, under the caller digit and
the independent epoch guide payload in the selected physical B.
Its token and first/last flags are distinct from logical data. -/
def texActualRootUnaryHeaderReadMaterial {p b h : Nat}
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) :
    Fin (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) :=
  unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w)

def texActualRootUnaryHeaderPutMaterial {p b h : Nat}
    (hd : 0<2*(p*(UnitRulerB b)))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) (first last : Bool) :
    Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) :=
  let gr:=texEpochRecordGuidePos hg
  let raw:=stationarySlotOld gr w
  let head:=texActualRootUnaryHeaderReadMaterial hr hg w
  stationarySlotWord (stationarySlotPayload gr w) (unitRulerPack hr (texHeaderPut hd head first last) (unitRulerBits raw))

def texActualRootUnaryHeaderKeptMaterial {p b h : Nat}
    (hd : 0<2*(p*(UnitRulerB b)))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) :=
  let gr:=texEpochRecordGuidePos hg
  (stationarySlotPayload gr w,unitRulerBits (stationarySlotOld gr w),texHeaderBody hd (texActualRootUnaryHeaderReadMaterial hr hg w))

theorem texActualRootUnaryHeaderPutFieldsMaterial {p b h : Nat}
    (hd : 0<2*(p*(UnitRulerB b)))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) (first last : Bool) :
    let out:=texActualRootUnaryHeaderPutMaterial hd hr hg w first last
    let code:=texActualRootUnaryHeaderReadMaterial hr hg out
    texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) out=true ∧
    rulerLowBit (texHeaderFlags hd code)=first ∧ rulerHighBit (texHeaderFlags hd code)=last ∧
    texActualRootUnaryHeaderKeptMaterial hd hr hg out=texActualRootUnaryHeaderKeptMaterial hd hr hg w :=by
  intro out code
  let gr:=texEpochRecordGuidePos hg
  let raw:=stationarySlotOld gr w
  let old:=texActualRootUnaryHeaderReadMaterial hr hg w
  let next:=texHeaderPut hd old first last
  let packed:=unitRulerPack hr next (unitRulerBits raw)
  have rawEq : stationarySlotOld gr out=packed:=stationarySlotOld_word gr _ _
  have payloadEq : stationarySlotPayload gr out=stationarySlotPayload gr w:=stationarySlotPayload_word gr _ _
  have f:=unitRulerPackFields hr next (unitRulerBits raw)
  have codeEq : code=next:=by
    unfold code texActualRootUnaryHeaderReadMaterial
    rw [rawEq]
    exact f.1
  have callerEq : unitRulerBits (stationarySlotOld gr out)=unitRulerBits raw:=by rw [rawEq]; exact f.2
  have own:=(texChildHeaderPackedWriter hd).exact old first last
  refine ⟨?_,?_,?_,?_⟩
  · change decide (unitRulerBits code=(1:Fin 4))=true
    rw [codeEq]
    exact own.1
  · rw [codeEq]
    exact own.2.1
  · rw [codeEq]
    exact own.2.2.1
  · change (stationarySlotPayload gr out,unitRulerBits (stationarySlotOld gr out),texHeaderBody hd code)=
      (stationarySlotPayload gr w,unitRulerBits raw,texHeaderBody hd old)
    rw [payloadEq,callerEq,codeEq]
    exact congrArg (fun z=>(stationarySlotPayload gr w,unitRulerBits raw,z)) own.2.2.2

end TwoTapes.Physical.Preparation
