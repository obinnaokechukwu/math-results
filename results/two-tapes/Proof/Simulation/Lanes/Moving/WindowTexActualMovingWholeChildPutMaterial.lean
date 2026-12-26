module
public import WindowTexActualEpochIncomingSlotLens
public import WindowTexActualSuccessShiftCapPairMaterial
public import WindowTexOriginalWindowCopybackActualLaneFields
public import WindowTexOriginalSharedRecordPut
public import WindowTexActualEpochLaneGuideLens
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Write the entire actual increasing child tuple, its own
recordEnd and recordLeft, then zero every reused alignment lane
on that scanned child-record cell. The original actual
stationary writer preserves header/return/deep raw metadata. -/
def texOriginalActualMovingWholeChildPut {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    (x : Fin (TexActualSuccessShiftA p a))
    (y : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
    Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let old:=stationarySlotOld (texEpochRecordGuidePos hg) y
  let value:=E.symm (texEpochIncomingSlotDatum hp E x)
  let edge:Fin 2:=if texEpochSlotOneWindowCap x then 1 else 0
  let raw:=texOriginalSharedRecordPut hp hd hh hr old value edge
  stationarySlotWord (stationarySlotWord (if slotLow x then (1:Fin 2) else 0) (D (fun _=>false))) raw

theorem texOriginalActualMovingWholeChildPutFields {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    (x : Fin (TexActualSuccessShiftA p a))
    (y : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
    let w:=texOriginalActualMovingWholeChildPut hp hd hh hr hg D E slotLow x y
    let raw:=stationarySlotOld (texEpochRecordGuidePos hg) w
    let old:=stationarySlotOld (texEpochRecordGuidePos hg) y
    (∀ j,texSharedWindowLaneWord hp hd hh hr E raw j=texEpochIncomingSlotDatum hp E x j) ∧
    texEpochRecordLeftRead hg w=slotLow x ∧
    (∀ j,texEpochLaneGuideRead D hg w j=false) ∧
    stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr raw)))=
      (if texEpochSlotOneWindowCap x then (1:Fin 2) else 0) ∧
    unitRulerBits raw=unitRulerBits old ∧
    unitRulerBits (unitRulerOld hr raw)=unitRulerBits (unitRulerOld hr old) ∧
    unitRulerBits (unitRulerOld hh (unitRulerOld hr raw))=unitRulerBits (unitRulerOld hh (unitRulerOld hr old)) := by
  intro w raw old
  let value:=E.symm (texEpochIncomingSlotDatum hp E x)
  let edge:Fin 2:=if texEpochSlotOneWindowCap x then 1 else 0
  have rawEq : raw=texOriginalSharedRecordPut hp hd hh hr old value edge := stationarySlotOld_word _ _ _
  have fields:=texOriginalSharedRecordPutFields hp hd hh hr old value edge
  have body:=stationaryTaggedSlotPutFields hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr old))) value edge
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    unfold texSharedWindowLaneWord
    rw [rawEq,fields.1,body.2.1,E.apply_symm_apply]
  · unfold w texOriginalActualMovingWholeChildPut texEpochRecordLeftRead
    rw [stationarySlotPayload_word,stationarySlotPayload_word]
    cases slotLow x <;> decide
  · intro j
    unfold w texOriginalActualMovingWholeChildPut texEpochLaneGuideRead texEpochRecordGuideRead
    rw [stationarySlotPayload_word,stationarySlotOld_word,D.symm_apply_apply]
  · rw [rawEq,fields.1]; exact body.2.2
  · rw [rawEq]; exact fields.2.1
  · rw [rawEq]; exact fields.2.2.1
  · rw [rawEq]; exact fields.2.2.2

def texOriginalActualMovingWholeChildDepositTable {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (slotLow : Fin (TexActualSuccessShiftA p a) → Bool) :
    Table 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  fun q x y=>if q=0 then
    let stop:=texEpochSlotOneWindowCap x
    ⟨if stop then 1 else 0,x,texOriginalActualMovingWholeChildPut hp hd hh hr hg D E slotLow x y,
      if stop then .stay else .right,if stop then .stay else .right⟩
  else ⟨q,x,y,.stay,.stay⟩

end TwoTapes.Physical.Preparation
