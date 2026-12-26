module
public import WindowTexActualFirstReturnBpObserverMaterial
public import WindowTexActualEpochLaneGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Composition of the actual cue author and selected returned
tuple write on one physical B word. The cue's raw frame word is
held, and the following tuple setter preserves the newly authored
outer payload. Hence original recordLeft/end/ancestor fields and
the freshly authored lane guides are all independent. -/
theorem texActualFirstReturnCueThenTupleFieldsMaterial {b p h k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (x y z : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (raw : stationarySlotOld (texEpochRecordGuidePos hg) y=stationarySlotOld (texEpochRecordGuidePos hg) x)
    (recordLeft : texEpochRecordLeftRead hg y=texEpochRecordLeftRead hg x)
    (payload : stationarySlotPayload (texEpochRecordGuidePos hg) z=stationarySlotPayload (texEpochRecordGuidePos hg) y)
    (held : texActualSharedUnitStationaryObserverMaterial hp hd hh hr (texEpochRecordGuidePos hg) z=
      texActualSharedUnitStationaryObserverMaterial hp hd hh hr (texEpochRecordGuidePos hg) y) :
    (∀ j,texEpochLaneGuideRead D hg z j=texEpochLaneGuideRead D hg y j) ∧
    texEpochRecordLeftRead hg z=texEpochRecordLeftRead hg x ∧
    texActualFirstReturnBEndMaterial hd hh hr (texEpochRecordGuidePos hg) z=
      texActualFirstReturnBEndMaterial hd hh hr (texEpochRecordGuidePos hg) x ∧
    (texActualSharedUnitStationaryObserverMaterial hp hd hh hr (texEpochRecordGuidePos hg) z).2=
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr (texEpochRecordGuidePos hg) x).2 ∧
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr z=texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr x := by
  let gr:=texEpochRecordGuidePos hg
  have rl : texEpochRecordLeftRead hg z=texEpochRecordLeftRead hg y := by
    unfold texEpochRecordLeftRead
    rw [payload]
  have oldEnd : texActualFirstReturnBEndMaterial hd hh hr gr y=texActualFirstReturnBEndMaterial hd hh hr gr x := by
    unfold texActualFirstReturnBEndMaterial texActualFirstReturnBRecordBodyMaterial
    rw [raw]
  have newEnd : texActualFirstReturnBEndMaterial hd hh hr gr z=texActualFirstReturnBEndMaterial hd hh hr gr y :=
    congrArg (fun u=>u.2.2.1) held
  have tail : (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr y).2=
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr x).2 := by
    unfold texActualSharedUnitStationaryObserverMaterial
    dsimp only
    rw [raw]
  have bpOld : texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr y=texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr x := by
    unfold texRefinedActualFullBpRead
    rw [raw]
  refine ⟨?_,rl.trans recordLeft,newEnd.trans oldEnd,(congrArg Prod.snd held).trans tail,
    (texActualFirstReturnBpOfStationaryObserverMaterial hg h0 hc hb hp hB hd hh hr z y held).trans bpOld⟩
  intro j
  unfold texEpochLaneGuideRead texEpochRecordGuideRead
  rw [payload]

end TwoTapes.Physical.Preparation
