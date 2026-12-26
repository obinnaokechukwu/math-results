module
public import WindowTexActualR6ConcreteMovingPostBanksMaterial
public import WindowTexFixedAllocatorBEnriched
public import WindowTexActualOuterGuideSlotCounterLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual success49 observers are the literal packed invariant carried
by the existing concrete allocator counter's oldWord. The dedicated
counter digit may change, while the old Bp guide and second ruler
bits and whole outer guide remain decodable; no new observer or
physical symbol is introduced. -/
theorem texActualConcreteMovingSuccessCounterFactorsMaterial {p b r : Nat}
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r) :
    let gr:=texEpochRecordGuidePos hg
    let inner:=texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr
    let F:=texActualOuterGuideSlotCounterLens gr inner
    let guide:=fun w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=1)
    let loB:=fun w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let hiB:=fun w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let view:=fun w:Fin (TexEpochRecordGuideSize r*(8*(2*(p*(4*(4*(4*(4*(2*b)))))))))=>stationarySlotPayload (by decide:0<8) (stationarySlotOld gr w)
    let readGuide:=fun w=>decide (stationarySlotPayload (h:=4) (by decide:0<2) (view w)=1)
    let loRead:=fun w=>rulerLowBit (stationarySlotOld (h:=4) (by decide:0<2) (view w))
    let hiRead:=fun w=>rulerHighBit (stationarySlotOld (h:=4) (by decide:0<2) (view w))
    let outerRead:=fun w=>stationarySlotPayload gr w
    (∀ w,guide w=readGuide (F.oldWord w)) ∧
    (∀ w,loB w=loRead (F.oldWord w)) ∧ (∀ w,hiB w=hiRead (F.oldWord w)) ∧
    (∀ w,stationarySlotPayload gr w=outerRead (F.oldWord w)) ∧
    (∀ x y,stationarySlotOld gr x=stationarySlotOld gr y→guide x=guide y) := by
  intro gr inner F guide loB hiB view readGuide loRead hiRead outerRead
  have oldView(w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)):
      view (F.oldWord w)=texFixedArithAllocatorOldView b0 hc hb hp hB hd hr (stationarySlotOld gr w):=by
    change stationarySlotPayload (by decide:0<8) (stationarySlotOld gr (F.oldWord w))=_
    rw [(texActualOuterGuideSlotCounterLensReadback gr inner w).2]
    exact (texFixedAllocatorLensWithAncestorsReads b0 hc hb hp hB hd hr (stationarySlotOld gr w)).1
  have bp(w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)):
      stationarySlotPayload (h:=4) (by decide:0<2) (view (F.oldWord w))=texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w:=by
    rw [oldView]
    unfold texFixedArithAllocatorOldView texRefinedActualFullBpRead
    exact stationarySlotPayload_word (by decide:0<2) _ _
  have bits(w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)):
      stationarySlotOld (h:=4) (by decide:0<2) (view (F.oldWord w))=
        unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)):=by
    rw [oldView]
    unfold texFixedArithAllocatorOldView
    exact stationarySlotOld_word (by decide:0<2) _ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro w
    exact congrArg (fun v:Fin 2=>decide (v=1)) (bp w).symm
  · intro w
    exact congrArg rulerLowBit (bits w).symm
  · intro w
    exact congrArg rulerHighBit (bits w).symm
  · intro w
    exact (texActualOuterGuideSlotCounterLensReadback gr inner w).1.symm
  · intro x y held
    unfold guide texRefinedActualFullBpRead
    rw [held]

end TwoTapes.Physical.Preparation
