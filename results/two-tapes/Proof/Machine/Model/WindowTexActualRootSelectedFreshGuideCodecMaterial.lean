module
public import WindowTexActualRootFreshGuideCoreMaterial
public import WindowTexActualSharedUnitRawSetterMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Write exactly the root's independently reserved left tag and
temporary last-lane right cue, and clear every stale logical lane
guide. The native full raw record and all its token/return/end/data
fields are unchanged. No old-carrier equality is asserted. -/
def texActualRootSelectedFreshGuidePutMaterial {b k h : Nat}
    (D : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (w : Fin (TexEpochRecordGuideSize h*b)) (t : Fin 4) :=
  texEpochLaneGuidePutAll D hg (texEpochRecordLeftPut hg w (rulerLowBit t))
    (fun j=>if j=Fin.last k then rulerHighBit t else false)

theorem texActualRootSelectedFreshGuidePutFieldsMaterial {b k h : Nat}
    (D : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (w : Fin (TexEpochRecordGuideSize h*b)) (t : Fin 4) :
    let out:=texActualRootSelectedFreshGuidePutMaterial D hg w t
    texEpochRecordLeftRead hg out=rulerLowBit t ∧
    texEpochLaneGuideRead D hg out (Fin.last k)=rulerHighBit t ∧
    (∀ j : Fin (k+1),j≠Fin.last k → texEpochLaneGuideRead D hg out j=false) ∧
    stationarySlotOld (texEpochRecordGuidePos hg) out=stationarySlotOld (texEpochRecordGuidePos hg) w := by
  intro out
  let x:=texEpochRecordLeftPut hg w (rulerLowBit t)
  let f:=fun j : Fin (k+1)=>if j=Fin.last k then rulerHighBit t else false
  have p:=texEpochRecordLeftPutFields hg w (rulerLowBit t)
  have q:=texEpochLaneGuidePutAllFields D hg x f
  refine ⟨q.2.1.trans p.1,?_,?_,q.2.2.1.trans p.2.2⟩
  · exact (q.1 (Fin.last k)).trans (ite_eq_left rfl)
  · intro j ne
    exact (q.1 j).trans (ite_eq_right ne)

theorem texActualRootFreshGuideTagRecoverMaterial (t : Fin 4) :
    rulerTwoBits (rulerLowBit t) (rulerHighBit t)=t := by
  have h : t.val=0 ∨ t.val=1 ∨ t.val=2 ∨ t.val=3 := by
    have bound:=t.isLt
    omega
  rcases h with h|h|h|h
  · have eq : t=(0:Fin 4):=Fin.ext h
    subst t; rfl
  · have eq : t=(1:Fin 4):=Fin.ext h
    subst t; rfl
  · have eq : t=(2:Fin 4):=Fin.ext h
    subst t; rfl
  · have eq : t=(3:Fin 4):=Fin.ext h
    subst t; rfl

/-- Actual selected raw B instance. The generic author’s two observers
are the full original raw B and literal shared-record tuple; both
are preserved by the independent outer-guide write. -/
def texActualRootSelectedFreshGuideCodecMaterial {p b k h : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (D : (Fin (k+1)→Bool)≃Fin h) :
    TexActualRootFreshGuideCodecMaterial (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)
      (TexOriginalSharedFrameB p b) p where
  tag w:=rulerTwoBits (texEpochRecordLeftRead hg w) (texEpochLaneGuideRead D hg w (Fin.last k))
  put:=texActualRootSelectedFreshGuidePutMaterial D hg
  rawData:=stationarySlotOld (texEpochRecordGuidePos hg)
  recordTuple w:=stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh
    (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w))))
  tagPut:=by
    intro w t
    have f:=texActualRootSelectedFreshGuidePutFieldsMaterial D hg w t
    rw [f.1,f.2.1]
    exact texActualRootFreshGuideTagRecoverMaterial t
  rawPut:=by
    intro w t
    exact (texActualRootSelectedFreshGuidePutFieldsMaterial D hg w t).2.2.2
  tuplePut:=by
    intro w t
    exact congrArg (fun raw=>stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr raw))))
      (texActualRootSelectedFreshGuidePutFieldsMaterial D hg w t).2.2.2

end TwoTapes.Physical.Preparation
