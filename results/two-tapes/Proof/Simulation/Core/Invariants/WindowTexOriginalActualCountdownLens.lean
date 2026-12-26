module
public import WindowTexActualSuccessShiftFullWordDepositMaterial
public import WindowTexOriginalOwnedSlotCounterAdvanceRows
public import WindowTexOriginalWindowCopybackActualLaneFields
public import WindowTexOriginalActualDetectorFieldPrimitiveCore
public import WindowUnaryShortShelfRepack
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The countdown is a local scratch mark in one existing
tuple lane on the original arithmetic stripe. Its glyph and
all original control bits, including the actual ordinal
counter under the record tuple, are retained. No carrier
extension or extra address is made. -/
def texOriginalActualCountdownPut {p b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (w : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (value : Bool) :=
  texEpochInitialWindowDepositWord hp hd hh hr E lane hg w
    ((texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) lane).1,value)

theorem texOriginalActualCountdownPutFields {p b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (w : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (value : Bool) :
    let z:=texOriginalActualCountdownPut hp hd hh hr hg E lane w value
    let read:=fun w j=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
    (read z lane=( (read w lane).1,value)) ∧
    (∀ j≠lane,read z j=read w j) ∧
    texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) z)=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) w) ∧
    stationarySlotPayload (texEpochRecordGuidePos hg) z=stationarySlotPayload (texEpochRecordGuidePos hg) w := by
  intro z read
  have h:=texEpochInitialWindowDepositWordFields hp hd hh hr E lane hg w ((read w lane).1,value)
  exact ⟨(h.1 lane).trans (ite_eq_left rfl),fun j hj=>(h.1 j).trans (ite_eq_right hj),h.2.1,h.2.2⟩

private theorem texOriginalActualUnitRulerReconstruct {b : Nat} (hb : 0<b) (w : Fin (UnitRulerB b)) :
    unitRulerPack hb (unitRulerOld hb w) (unitRulerBits w)=w := by
  exact unaryShortBaseRepack hb w

private theorem texActualCountdownSlotReconstructMaterial {p h : Nat} (hp : 0<p) (w : Fin (p*h)) :
    stationarySlotWord (stationarySlotPayload hp w) (stationarySlotOld hp w)=w := by
  exact (texEpochActualSlotSplit hp).symm_apply_apply w

/-- Original physical B word injectivity from actual raw
control and all selected record lane values. -/
theorem texOriginalActualMirrorWordExt {p b k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (E : Fin p≃TexOriginalLogicalRecord k g)
    (x y : Fin (TexOriginalSharedFrameB p b))
    (controls : texEpochMirrorRawControl hp hd hh hr x=texEpochMirrorRawControl hp hd hh hr y)
    (lanes : ∀ j,texSharedWindowLaneWord hp hd hh hr E x j=texSharedWindowLaneWord hp hd hh hr E y j) : x=y := by
  let body:=fun w=>unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w))
  have data:stationaryTaggedSlotData hp (body x)=stationaryTaggedSlotData hp (body y):=E.injective (funext lanes)
  have e0:=congrArg Prod.fst controls
  have e1:=congrArg (fun v=>v.2.1) controls
  have e2:=congrArg (fun v=>v.2.2.1) controls
  have e3:=congrArg (fun v=>v.2.2.2.1) controls
  have old:=congrArg (fun v=>v.2.2.2.2) controls
  have bodyEq:body x=body y:=by
    have reconstruct(w : Fin (2*(p*(UnitRulerB b)))) :
        stationarySlotWord (stationaryTaggedSlotLast w)
          (stationarySlotWord (stationaryTaggedSlotData hp w) (stationaryTaggedSlotOld hp w))=w:=by
      unfold stationaryTaggedSlotLast stationaryTaggedSlotData stationaryTaggedSlotOld
      rw [texActualCountdownSlotReconstructMaterial hp,texActualCountdownSlotReconstructMaterial (by decide : 0<2)]
    rw [←reconstruct (body x),←reconstruct (body y),data]
    change stationaryTaggedSlotLast (body x)=stationaryTaggedSlotLast (body y) at e3
    change stationaryTaggedSlotOld hp (body x)=stationaryTaggedSlotOld hp (body y) at old
    rw [e3,old]
  have h1:unitRulerOld hh (unitRulerOld hr x)=unitRulerOld hh (unitRulerOld hr y):=by
    rw [←texOriginalActualUnitRulerReconstruct hd (unitRulerOld hh (unitRulerOld hr x)),
        ←texOriginalActualUnitRulerReconstruct hd (unitRulerOld hh (unitRulerOld hr y))]
    change unitRulerPack hd (body x) _=unitRulerPack hd (body y) _
    rw [bodyEq]
    exact congrArg (unitRulerPack hd (body y)) e2
  have h2:unitRulerOld hr x=unitRulerOld hr y:=by
    rw [←texOriginalActualUnitRulerReconstruct hh (unitRulerOld hr x),
        ←texOriginalActualUnitRulerReconstruct hh (unitRulerOld hr y),h1]
    exact congrArg (unitRulerPack hh (unitRulerOld hh (unitRulerOld hr y))) e1
  rw [←texOriginalActualUnitRulerReconstruct hr x,←texOriginalActualUnitRulerReconstruct hr y,h2]
  exact congrArg (unitRulerPack hr (unitRulerOld hr y)) e0

theorem texOriginalActualCountdownPutTwice {p b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (w : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (x y : Bool) :
    let put:=texOriginalActualCountdownPut hp hd hh hr hg E lane
    put (put w x) y=put w y := by
  intro put
  have a:=texOriginalActualCountdownPutFields hp hd hh hr hg E lane w x
  have b:=texOriginalActualCountdownPutFields hp hd hh hr hg E lane (put w x) y
  have c:=texOriginalActualCountdownPutFields hp hd hh hr hg E lane w y
  have raw:stationarySlotOld (texEpochRecordGuidePos hg) (put (put w x) y)=stationarySlotOld (texEpochRecordGuidePos hg) (put w y):=by
    apply texOriginalActualMirrorWordExt hp hd hh hr E
    · exact (b.2.2.1.trans a.2.2.1).trans c.2.2.1.symm
    · intro j
      by_cases h:j=lane
      · subst j
        exact (b.1.trans (congrArg (fun v=>(v.1,y)) a.1)).trans c.1.symm
      · exact ((b.2.1 j h).trans (a.2.1 j h)).trans (c.2.1 j h).symm
  rw [←texActualCountdownSlotReconstructMaterial (texEpochRecordGuidePos hg) (put (put w x) y),
      ←texActualCountdownSlotReconstructMaterial (texEpochRecordGuidePos hg) (put w y),raw,
      b.2.2.2,a.2.2.2,c.2.2.2]

/-- Exact countdown lens. Its oldWord is the complete actual
word with only this one scratch mark normalized to false.
Thus an arithmetic update cannot change the original ordinal,
any unrelated lane, guide, header or caller field. -/
def texOriginalActualCountdownLens {p b k g r raw : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (F : TexSlotCounterLens (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) raw)
    (loHeld : ∀ x y,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) x)=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) y)→F.lo x=F.lo y)
    (hiHeld : ∀ x y,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) x)=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) y)→F.hi x=F.hi y) :
    TexSlotCounterLens (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) where
  digit:=fun w=>(texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) lane).2
  put:=texOriginalActualCountdownPut hp hd hh hr hg E lane
  lo:=F.lo
  hi:=F.hi
  oldWord:=fun w=>texOriginalActualCountdownPut hp hd hh hr hg E lane w false
  digitPut:=fun w v=>congrArg Prod.snd (texOriginalActualCountdownPutFields hp hd hh hr hg E lane w v).1
  loPut:=fun w v=>loHeld _ _ (texOriginalActualCountdownPutFields hp hd hh hr hg E lane w v).2.2.1
  hiPut:=fun w v=>hiHeld _ _ (texOriginalActualCountdownPutFields hp hd hh hr hg E lane w v).2.2.1
  oldPut:=fun w v=>texOriginalActualCountdownPutTwice hp hd hh hr hg E lane w v false

end TwoTapes.Physical.Preparation
