module
public import WindowTexChildHeaderPackedClassifier
public import WindowTexActualEpochRecordLeftGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual late moving writer acts on the existing raw header
nested under the independent return digit and fixed outer guide.
Only the header letter is changed, using the already verified packed
header writer; the raw body, return digit and whole outer guide echo. -/
def texActualLateMovingFullHeaderPutMaterial {b r:Nat}
    (hb:0<b) (hr:0<TexChildHeaderAlphabet b) (gr:0<r)
    (w:Fin (r*UnitRulerB (TexChildHeaderAlphabet b))) (f l:Bool) :
    Fin (r*UnitRulerB (TexChildHeaderAlphabet b)) :=
  let old:=stationarySlotOld gr w
  let raw:=unitRulerOld hr old
  stationarySlotWord (stationarySlotPayload gr w)
    (unitRulerPack hr (texHeaderPut hb raw f l) (unitRulerBits old))

theorem texActualLateMovingFullHeaderPutFieldsMaterial {b r:Nat}
    (hb:0<b) (hr:0<TexChildHeaderAlphabet b) (gr:0<r)
    (w:Fin (r*UnitRulerB (TexChildHeaderAlphabet b))) (f l:Bool) :
    let H:=texChildHeaderPackedWriter hb
    let y:=texActualLateMovingFullHeaderPutMaterial hb hr gr w f l
    let raw:=unitRulerOld hr (stationarySlotOld gr w)
    let new:=unitRulerOld hr (stationarySlotOld gr y)
    H.token new=true ∧ H.first new=f ∧ H.last new=l ∧
    unitRulerBits (stationarySlotOld gr y)=unitRulerBits (stationarySlotOld gr w) ∧
    stationarySlotPayload gr y=stationarySlotPayload gr w ∧ H.preserved new=H.preserved raw := by
  intro H y raw new
  have outer:stationarySlotOld gr y=
      unitRulerPack hr (texHeaderPut hb raw f l) (unitRulerBits (stationarySlotOld gr w)) :=
    stationarySlotOld_word gr _ _
  have inner:=unitRulerPackFields hr (texHeaderPut hb raw f l) (unitRulerBits (stationarySlotOld gr w))
  have newEq:new=texHeaderPut hb raw f l:=by
    change unitRulerOld hr (stationarySlotOld gr y)=_
    rw [outer]
    exact inner.1
  have letters:=H.exact raw f l
  refine ⟨?_,?_,?_,?_,stationarySlotPayload_word gr _ _,?_⟩
  · rw [newEq]; exact letters.1
  · rw [newEq]; exact letters.2.1
  · rw [newEq]; exact letters.2.2.1
  · rw [outer]; exact inner.2
  · rw [newEq]; exact letters.2.2.2

def texActualLateMovingFullHeaderWriterMaterial {b r:Nat}
    (hb:0<b) (hr:0<TexChildHeaderAlphabet b) (gr:0<r) :
    TexChildHeaderWriter (r*UnitRulerB (TexChildHeaderAlphabet b)) b where
  preserved:=fun w=>(texChildHeaderPackedWriter hb).preserved (unitRulerOld hr (stationarySlotOld gr w))
  token:=fun w=>(texChildHeaderPackedWriter hb).token (unitRulerOld hr (stationarySlotOld gr w))
  first:=fun w=>(texChildHeaderPackedWriter hb).first (unitRulerOld hr (stationarySlotOld gr w))
  last:=fun w=>(texChildHeaderPackedWriter hb).last (unitRulerOld hr (stationarySlotOld gr w))
  put:=texActualLateMovingFullHeaderPutMaterial hb hr gr
  exact:=by
    intro w f l
    have fields:=texActualLateMovingFullHeaderPutFieldsMaterial hb hr gr w f l
    exact ⟨fields.1,fields.2.1,fields.2.2.1,fields.2.2.2.2.2⟩

theorem texActualLateMovingFullHeaderLetterMaterial {b r:Nat}
    (hb:0<b) (hr:0<TexChildHeaderAlphabet b) (gr:0<r)
    (w:Fin (r*UnitRulerB (TexChildHeaderAlphabet b))) :
    let H:=texActualLateMovingFullHeaderWriterMaterial hb hr gr
    let x:=unitRulerOld hr (stationarySlotOld gr w)
    (H.token w,H.first w,H.last w)=
      (decide (unitRulerBits x=(1:Fin 4)),rulerLowBit (texHeaderFlags hb x),rulerHighBit (texHeaderFlags hb x)) := by
  rfl

end TwoTapes.Physical.Preparation
