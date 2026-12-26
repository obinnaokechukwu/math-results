module
public import WindowTexOriginalActualOuterGuideCountCodec
public import WindowTexPreparedBankCountView
public import WindowTexNestedChildEntranceFromActualDeposit
public import WindowTexActualSharedUnitRawSetterMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected nested prepared record chart of the chosen E,
not a new historical tuple encoding: U.keepB strips the genuine
outer guide and old return layer, then the authored header-count
decoder yields precisely the physical stationaryTaggedSlotData
read by the selected unit writer. The original header token,
first and last fields are the same literal packed digits.
Any later A-only wrapper must retain this very B projection. -/
theorem texActualOuterPreparedUnitReaderFieldsMaterial {a b r p pa pb h k g : Nat}
    (hA : 0<ConsumedPackedA a) (hr : 0<r) (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<h)
    (raw : UnaryCountCodec (ConsumedPackedA a) b pa pb)
    (E : Fin p≃(Fin k→Fin g×Bool))
    (w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) (j : Fin k) :
    let gr:=texEpochRecordGuidePos hg
    let base:=texPreparedBankCountCodec hA hr hb hp hbody hret raw
    let U:=texOriginalActualOuterGuideCountCodec base hg
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let lane:=texActualSharedUnitLaneMaterial hp hbody (texHeaderBasePositive _ hbody) hret gr E w j
    let headWord:=unitRulerOld hret (stationarySlotOld gr w)
    V.symbol (U.keepB w) j=lane.1 ∧
    V.marked (U.keepB w) j=lane.2 ∧
    U.token (U.keepB w)=texActualSharedUnitTokenMaterial hret gr w ∧
    U.first (U.keepB w)=rulerLowBit (texHeaderFlags hbody headWord) ∧
    U.last (U.keepB w)=rulerHighBit (texHeaderFlags hbody headWord) := by
  intro gr base U V lane headWord
  let prepared:=texPreparedAChildCountCodec hA hr raw
  let nested:=texNestedChildCountCodec prepared hb hp
  let header:=texHeaderUnaryCountCodec nested hbody
  have decode:=texNestedChildAuthenticRecordDecode prepared hb hp hbody headWord
  have fields:=texHeaderCountViewFields nested hbody headWord
  have rawEq : texHeaderBody hp (header.keepB headWord)=stationaryTaggedSlotData hp (texHeaderBody hbody headWord) := decode
  have flagEq : texHeaderFlags hp (header.keepB headWord)=texHeaderFlags hbody headWord := fields.2.1
  have tokenEq : unitRulerBits (header.keepB headWord)=unitRulerBits headWord := fields.2.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (E (texHeaderBody hp (header.keepB headWord)) j).1=lane.1
    rw [rawEq]
    rfl
  · change (E (texHeaderBody hp (header.keepB headWord)) j).2=lane.2
    rw [rawEq]
    rfl
  · change decide (unitRulerBits (header.keepB headWord)=(1:Fin 4))=decide (unitRulerBits headWord=(1:Fin 4))
    rw [tokenEq]
  · change rulerLowBit (texHeaderFlags hp (header.keepB headWord))=rulerLowBit (texHeaderFlags hbody headWord)
    rw [flagEq]
  · change rulerHighBit (texHeaderFlags hp (header.keepB headWord))=rulerHighBit (texHeaderFlags hbody headWord)
    rw [flagEq]

end TwoTapes.Physical.Preparation
