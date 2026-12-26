module
public import WindowTexActualSelectedMirrorRawParentFieldsMaterial
public import WindowTexActualSelectedFrameI1RawColumnsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual chosen recursive U header observer agrees on words
having equal genuine mirror raw-control. This is the same reader
used by selected I1 and strict I4, not a substituted raw header. -/
theorem texActualSelectedPostRawHeaderReaderMaterial {a b r p pa pb h k g:Nat}
    (hA:0<ConsumedPackedA a) (hrA:0<r) (hb:0<b) (hp:0<p)
    (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<h)
    (raw:UnaryCountCodec (ConsumedPackedA a) b pa pb) (E:Fin p≃(Fin k→Fin g×Bool)) (kPos:0<k)
    (x y:Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) :
    let gr:=texEpochRecordGuidePos hg
    let base:=texPreparedBankCountCodec hA hrA hb hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr x)=texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr y) →
    (token x,first x,last x)=(token y,first y,last y) := by
  intro gr base U token first last held
  let lane : Fin k:=⟨0,kPos⟩
  have fx:=texActualSelectedFullReaderColumnMaterial hA hrA hb hp hd hr hg raw E x lane
  have fy:=texActualSelectedFullReaderColumnMaterial hA hrA hb hp hd hr hg raw E y lane
  have tokenBits : unitRulerBits (unitRulerOld hr (stationarySlotOld gr x))=
      unitRulerBits (unitRulerOld hr (stationarySlotOld gr y)) := congrArg (fun t=>t.2.1) held
  have flags : texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr x))=
      texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr y)) := congrArg (fun t=>t.2.2.1) held
  have tokenRaw : texActualSharedUnitTokenMaterial hr gr x=texActualSharedUnitTokenMaterial hr gr y := by
    unfold texActualSharedUnitTokenMaterial
    rw [tokenBits]
  exact Prod.ext (fx.2.2.1.trans (tokenRaw.trans fy.2.2.1.symm))
    (Prod.ext (fx.2.2.2.1.trans ((congrArg rulerLowBit flags).trans fy.2.2.2.1.symm))
      (fx.2.2.2.2.trans ((congrArg rulerHighBit flags).trans fy.2.2.2.2.symm)))

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual chosen recursive U header observer agrees on words
having equal genuine mirror raw-control. This is the same reader
used by selected I1 and strict I4, not a substituted raw header. -/
theorem texActualSelectedPostHeaderReaderOfRawDigitsMaterial {a b r p pa pb h k g:Nat}
    (hA:0<ConsumedPackedA a) (hrA:0<r) (hb:0<b) (hp:0<p)
    (hd:0<2*(p*(UnitRulerB b))) (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<h)
    (raw:UnaryCountCodec (ConsumedPackedA a) b pa pb) (E:Fin p≃(Fin k→Fin g×Bool)) (kPos:0<k)
    (x y:Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) :
    let gr:=texEpochRecordGuidePos hg
    let base:=texPreparedBankCountCodec hA hrA hb hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    texActualSharedUnitTokenMaterial hr gr x=texActualSharedUnitTokenMaterial hr gr y →
    texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr x))=
      texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr y)) →
    (token x,first x,last x)=(token y,first y,last y) := by
  intro gr base U token first last tokenRaw flags
  let lane : Fin k:=⟨0,kPos⟩
  have fx:=texActualSelectedFullReaderColumnMaterial hA hrA hb hp hd hr hg raw E x lane
  have fy:=texActualSelectedFullReaderColumnMaterial hA hrA hb hp hd hr hg raw E y lane
  exact Prod.ext (fx.2.2.1.trans (tokenRaw.trans fy.2.2.1.symm))
    (Prod.ext (fx.2.2.2.1.trans ((congrArg rulerLowBit flags).trans fy.2.2.2.1.symm))
      (fx.2.2.2.2.trans ((congrArg rulerHighBit flags).trans fy.2.2.2.2.symm)))

end TwoTapes.Physical.Preparation
