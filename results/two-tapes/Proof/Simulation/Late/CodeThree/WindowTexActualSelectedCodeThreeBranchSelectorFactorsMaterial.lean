module
public import WindowTexActualConcreteMovingSuccessCounterFactorsMaterial
public import WindowTexActualMovingStageObserversMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal selected branch19 guide, low and physical home readers
factor through the same actual allocator A navigation and nested B
arithmetic fields. The actual enriched counter oldWord reader uses
its previously measured concrete Bp readback, not a new decoder. -/
theorem texActualSelectedCodeThreeBranchSelectorFactorsMaterial {p a b r:Nat}
    (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hg:0<r) (h0:0<2*b) (hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) :
    let gr:=texEpochRecordGuidePos hg
    let inner:=texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr
    let F:=texActualOuterGuideSlotCounterLens gr inner
    let guide:=fun w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=1)
    let low:=fun w:Fin (TexActualSuccessShiftA p a)=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let homeA:=fun w:Fin (TexActualSuccessShiftA p a)=>texSelectedAllocatorRawOrigin ha0
      (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    let view:=fun w:Fin (TexEpochRecordGuideSize r*(8*(2*(p*(4*(4*(4*(4*(2*b)))))))))=>
      stationarySlotPayload (by decide:0<8) (stationarySlotOld gr w)
    let homeB:=fun w=>decide (stationarySlotPayload (h:=4) (by decide:0<2) (view w)=1)
    (∀ w,guide w=decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))) ∧
    (∀ x y,texActualMovingStageNavReadMaterial hN hw ha hA hp x=
      texActualMovingStageNavReadMaterial hN hw ha hA hp y → low x=low y) ∧
    (∀ x y,texActualMovingStageNavReadMaterial hN hw ha hA hp x=
      texActualMovingStageNavReadMaterial hN hw ha hA hp y → homeA x=homeA y) ∧
    (∀ x y,texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld gr x)=
      texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld gr y) →
      stationarySlotPayload gr x=stationarySlotPayload gr y → homeB (F.oldWord x)=homeB (F.oldWord y)) ∧
    ∀ w,homeB (F.oldWord w)=guide w := by
  intro gr inner F guide low homeA view homeB
  have same (w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)):guide w=homeB (F.oldWord w):=
    (texActualConcreteMovingSuccessCounterFactorsMaterial h0 hc hb hp hB hd hr hg).1 w
  refine ⟨fun _=>rfl,?_,?_,?_,fun w=>(same w).symm⟩
  · intro x y eq
    exact congrArg (fun w=>rulerLowBit (unitRulerBits w)) eq
  · intro x y eq
    change texSelectedAllocatorRawOrigin ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp x)=
      texSelectedAllocatorRawOrigin ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp y)
    exact congrArg (texSelectedAllocatorRawOrigin ha0) eq
  · intro x y eq _
    have held:guide x=guide y := by
      unfold guide texRefinedActualFullBpRead
      rw [eq]
    exact (same x).symm.trans (held.trans (same y))

end TwoTapes.Physical.Preparation
